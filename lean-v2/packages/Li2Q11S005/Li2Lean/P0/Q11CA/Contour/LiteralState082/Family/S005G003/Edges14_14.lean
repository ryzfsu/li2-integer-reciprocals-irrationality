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

def q11EdgeS005G003082E0U : Rat := ((11550944818861006287649 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082E0LogArgument : Rat := ((217402404617526283778013099733135112529947201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082E0AtanArgument : Rat := ((11550944818861006287649 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082E0U_exact : q11EdgeS005G003082X = q11EdgeS005G003082E0U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E0U = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11550944818861006287649 : Int) * 8202764188675058005000 = (11550944818861006287649 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082X = q11EdgeS005G003082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G003082E0LogArgument_exact : q11EdgeS005G003082E0U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082E0LogArgument := by
  have hBridge1 : q11EdgeS005G003082E0U = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11550944818861006287649 : Int) * (11550944818861006287649 : Int) * (67285340335009982600929153190114580025000000 : Int) = (133424326208371925357910599733135112529947201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0U * q11EdgeS005G003082E0U) = N3.frac (133424326208371925357910599733135112529947201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0U ^ 2) = (q11EdgeS005G003082E0U * q11EdgeS005G003082E0U) := pow_two q11EdgeS005G003082E0U
  have hBridge8 : (q11EdgeS005G003082E0U ^ 2) = N3.frac (133424326208371925357910599733135112529947201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((133424326208371925357910599733135112529947201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (217402404617526283778013099733135112529947201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082E0U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (217402404617526283778013099733135112529947201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082E0LogArgument = N3.frac (217402404617526283778013099733135112529947201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (217402404617526283778013099733135112529947201 : Int) * 67285340335009982600929153190114580025000000 = (217402404617526283778013099733135112529947201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082E0U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082E0AtanArgument_exact : q11EdgeS005G003082E0U / q11EdgeS005G003082Y = q11EdgeS005G003082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G003082E0U = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11550944818861006287649 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (11550944818861006287649 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E0U / q11EdgeS005G003082Y) = N3.frac (11550944818861006287649) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082E0AtanArgument = N3.frac (11550944818861006287649) (9163955391050000000000) := by simp only [q11EdgeS005G003082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11550944818861006287649 : Int) * 9163955391050000000000 = (11550944818861006287649 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082E0U / q11EdgeS005G003082Y) = q11EdgeS005G003082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082E0LogK : Int := 2
def q11EdgeS005G003082E0LogDown : Rat := ((888144693157 : Rat) / 1099511627776)
def q11EdgeS005G003082E0LogUp : Rat := ((444072346579 : Rat) / 549755813888)
def q11EdgeS005G003082E0LogY : Rat := ((-211366934619 : Rat) / 1987656320933)
theorem q11EdgeS005G003082E0LogK_exact : logRed q11EdgeS005G003082E0LogArgument = q11EdgeS005G003082E0LogK := by
  have hBridge1 : q11EdgeS005G003082E0LogArgument = N3.frac (217402404617526283778013099733135112529947201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2306037420923460092131906345994455909892801 : Int) * 217402404617526283778013099733135112529947201 + (-7450925832441722213729187651075268314719604 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082E0LogArgument.num = (217402404617526283778013099733135112529947201 : Int) ∧ q11EdgeS005G003082E0LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (2306037420923460092131906345994455909892801) (-7450925832441722213729187651075268314719604) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 217402404617526283778013099733135112529947201 := by decide +kernel
  have hInt6 : (217402404617526283778013099733135112529947201 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 217402404617526283778013099733135112529947201 = 147 := N3.log2 hInt5 hInt6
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
  have hInt21 : (217402404617526283778013099733135112529947201 : Int) * 1 * (269141361340039930403716612760458320100000000 : Int) = (217402404617526283778013099733135112529947201 : Int) * 67285340335009982600929153190114580025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082E0LogArgument / pow2z (2 : Int)) = N3.frac (217402404617526283778013099733135112529947201) (269141361340039930403716612760458320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (217402404617526283778013099733135112529947201 : Int) * 3 ≤ (4 : Int) * 269141361340039930403716612760458320100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (269141361340039930403716612760458320100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 269141361340039930403716612760458320100000000 ≤ (217402404617526283778013099733135112529947201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 217402404617526283778013099733135112529947201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G003082E0LogDown_exact : rdn (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK) = q11EdgeS005G003082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G003082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogArgument = N3.frac (217402404617526283778013099733135112529947201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269141361340039930403716612760458320100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (217402404617526283778013099733135112529947201 : Int) * 1 * (269141361340039930403716612760458320100000000 : Int) = (217402404617526283778013099733135112529947201 : Int) * 67285340335009982600929153190114580025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK) = N3.frac (217402404617526283778013099733135112529947201) (269141361340039930403716612760458320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (269141361340039930403716612760458320100000000 : Nat) := by decide +kernel
  have hInt17 : (888144693157 : Int) * 269141361340039930403716612760458320100000000 ≤ (217402404617526283778013099733135112529947201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (217402404617526283778013099733135112529947201 : Int) * 1099511627776 < ((888144693157 : Int)+1) * 269141361340039930403716612760458320100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK)) = N3.frac (888144693157) 1099511627776 := root129_rdn_cert (888144693157 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082E0LogDown = N3.frac (888144693157) (1099511627776) := by simp only [q11EdgeS005G003082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (888144693157 : Int) * 1099511627776 = (888144693157 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK)) = q11EdgeS005G003082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082E0LogUp_exact : rup (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK) = q11EdgeS005G003082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G003082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogArgument = N3.frac (217402404617526283778013099733135112529947201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269141361340039930403716612760458320100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (217402404617526283778013099733135112529947201 : Int) * 1 * (269141361340039930403716612760458320100000000 : Int) = (217402404617526283778013099733135112529947201 : Int) * 67285340335009982600929153190114580025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK) = N3.frac (217402404617526283778013099733135112529947201) (269141361340039930403716612760458320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (269141361340039930403716612760458320100000000 : Nat) := by decide +kernel
  have hInt17 : ((888144693158 : Int)-1) * 269141361340039930403716612760458320100000000 < (217402404617526283778013099733135112529947201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (217402404617526283778013099733135112529947201 : Int) * 1099511627776 ≤ (888144693158 : Int) * 269141361340039930403716612760458320100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK)) = N3.frac (888144693158) 1099511627776 := root129_rup_cert (888144693158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082E0LogUp = N3.frac (444072346579) (549755813888) := by simp only [q11EdgeS005G003082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (888144693158 : Int) * 549755813888 = (444072346579 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082E0LogArgument / pow2z q11EdgeS005G003082E0LogK)) = q11EdgeS005G003082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082E0LogY_exact : logCoordinate q11EdgeS005G003082E0LogDown = q11EdgeS005G003082E0LogY := by
  have hBridge1 : q11EdgeS005G003082E0LogDown = N3.frac (888144693157) (1099511627776) := by simp only [q11EdgeS005G003082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((888144693157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-211366934619 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082E0LogDown - (1 : Rat)) = N3.frac (-211366934619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((888144693157 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1987656320933 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082E0LogDown + (1 : Rat)) = N3.frac (1987656320933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-211366934619 : Int) * 1099511627776 * (1987656320933 : Int) = (-211366934619 : Int) * 1099511627776 * (1987656320933 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082E0LogDown - (1 : Rat)) / (q11EdgeS005G003082E0LogDown + (1 : Rat))) = N3.frac (-211366934619) (1987656320933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082E0LogDown = ((q11EdgeS005G003082E0LogDown - (1 : Rat)) / (q11EdgeS005G003082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082E0LogDown = N3.frac (-211366934619) (1987656320933) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-211366934619 : Int) * 1987656320933 = (-211366934619 : Int) * 1987656320933 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082E0LogDown = q11EdgeS005G003082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082E0LogH0 : Rat := ((371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708 : Rat) / 370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865)
def q11EdgeS005G003082E0LogH1 : Rat := ((94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289 : Rat) / 281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355)
def q11EdgeS005G003082E0LogH2 : Rat := ((4786997394027231373992723885620951724137824188321650509419888615017925685088 : Rat) / 23741518579930736474727187004360717357215607493685839441626022997824640565065)
def q11EdgeS005G003082E0LogH3 : Rat := ((173219153251846082361005831463731909463830037667015 : Rat) / 1201865591148108788413800376785839016891479729352317)
def q11EdgeS005G003082E0LogH4 : Rat := ((43860637981046093619971828 : Rat) / 391126987364346000305058411)
def q11EdgeS005G003082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082E0LogP1 : Rat := ((44675981050232620675161 : Rat) / 3950777650144909093990489)
def q11EdgeS005G003082E0LogP2 : Rat := ((1995943282800744216250716195776612359482375921 : Rat) / 15608644040884529719659745153062844375214022459121)
def q11EdgeS005G003082E0LogP3 : Rat := ((89170724279745137205142270690061531194941767479368464577223429198281 : Rat) / 61666282025794120713577109102235629499261318165417764783444215578765300169)
def q11EdgeS005G003082E0LogP4 : Rat := ((3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241 : Rat) / 243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641)
def q11EdgeS005G003082E0LogP5 : Rat := ((177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801 : Rat) / 962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449)
def q11EdgeS005G003082E0LogP6 : Rat := ((7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961 : Rat) / 3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561)
theorem q11EdgeS005G003082E0LogH6_exact : hsum (q11EdgeS005G003082E0LogY ^ 2) 6 0 = q11EdgeS005G003082E0LogH6 := by
  have hBridge1 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge8 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082E0LogH5_exact : hsum (q11EdgeS005G003082E0LogY ^ 2) 5 1 = q11EdgeS005G003082E0LogH5 := by
  have hBridge1 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge8 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44675981050232620675161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3950777650144909093990489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH6)) = q11EdgeS005G003082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 5 0 q11EdgeS005G003082E0LogH6 q11EdgeS005G003082E0LogH5 q11EdgeS005G003082E0LogH6_exact hBridge32
theorem q11EdgeS005G003082E0LogH4_exact : hsum (q11EdgeS005G003082E0LogY ^ 2) 4 2 = q11EdgeS005G003082E0LogH4 := by
  have hBridge1 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge8 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogH4 = N3.frac (43860637981046093619971828) (391126987364346000305058411) := by simp only [q11EdgeS005G003082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43458554151594000033895379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44675981050232620675161 : Int) * (1 : Int) * (43458554151594000033895379 : Int) = (44675981050232620675161 : Int) * 3950777650144909093990489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH5) = N3.frac (44675981050232620675161) (43458554151594000033895379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43458554151594000033895379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (391126987364346000305058411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43458554151594000033895379 + (44675981050232620675161 : Int) * 9) * (391126987364346000305058411 : Int) = (43860637981046093619971828 : Int) * 9 * 43458554151594000033895379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH5)) = N3.frac (43860637981046093619971828) (391126987364346000305058411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (391126987364346000305058411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (391126987364346000305058411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43860637981046093619971828 : Int) * 391126987364346000305058411 = (43860637981046093619971828 : Int) * 391126987364346000305058411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH5)) = q11EdgeS005G003082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 4 1 q11EdgeS005G003082E0LogH5 q11EdgeS005G003082E0LogH4 q11EdgeS005G003082E0LogH5_exact hBridge32
theorem q11EdgeS005G003082E0LogH3_exact : hsum (q11EdgeS005G003082E0LogY ^ 2) 3 3 = q11EdgeS005G003082E0LogH3 := by
  have hBridge1 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge8 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogH3 = N3.frac (173219153251846082361005831463731909463830037667015) (1201865591148108788413800376785839016891479729352317) := by simp only [q11EdgeS005G003082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E0LogH4 = N3.frac (43860637981046093619971828) (391126987364346000305058411) := by simp only [q11EdgeS005G003082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (391126987364346000305058411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (171695084449729826916257196683691288127354247050331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44675981050232620675161 : Int) * (43860637981046093619971828 : Int) * (171695084449729826916257196683691288127354247050331 : Int) = (217724114588036492106947825720088762353684373812 : Int) * 3950777650144909093990489 * 391126987364346000305058411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH4) = N3.frac (217724114588036492106947825720088762353684373812) (171695084449729826916257196683691288127354247050331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (171695084449729826916257196683691288127354247050331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1201865591148108788413800376785839016891479729352317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 171695084449729826916257196683691288127354247050331 + (217724114588036492106947825720088762353684373812 : Int) * 7) * (1201865591148108788413800376785839016891479729352317 : Int) = (173219153251846082361005831463731909463830037667015 : Int) * 7 * 171695084449729826916257196683691288127354247050331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH4)) = N3.frac (173219153251846082361005831463731909463830037667015) (1201865591148108788413800376785839016891479729352317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1201865591148108788413800376785839016891479729352317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1201865591148108788413800376785839016891479729352317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (173219153251846082361005831463731909463830037667015 : Int) * 1201865591148108788413800376785839016891479729352317 = (173219153251846082361005831463731909463830037667015 : Int) * 1201865591148108788413800376785839016891479729352317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH4)) = q11EdgeS005G003082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 3 2 q11EdgeS005G003082E0LogH4 q11EdgeS005G003082E0LogH3 q11EdgeS005G003082E0LogH4_exact hBridge32
theorem q11EdgeS005G003082E0LogH2_exact : hsum (q11EdgeS005G003082E0LogY ^ 2) 2 4 = q11EdgeS005G003082E0LogH2 := by
  have hBridge1 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge8 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogH2 = N3.frac (4786997394027231373992723885620951724137824188321650509419888615017925685088) (23741518579930736474727187004360717357215607493685839441626022997824640565065) := by simp only [q11EdgeS005G003082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E0LogH3 = N3.frac (173219153251846082361005831463731909463830037667015) (1201865591148108788413800376785839016891479729352317) := by simp only [q11EdgeS005G003082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1201865591148108788413800376785839016891479729352317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4748303715986147294945437400872143471443121498737167888325204599564928113013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44675981050232620675161 : Int) * (173219153251846082361005831463731909463830037667015 : Int) * (4748303715986147294945437400872143471443121498737167888325204599564928113013 : Int) = (7738735608216815809457296949761650538940537916896524218936803090599514415 : Int) * 3950777650144909093990489 * 1201865591148108788413800376785839016891479729352317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH3) = N3.frac (7738735608216815809457296949761650538940537916896524218936803090599514415) (4748303715986147294945437400872143471443121498737167888325204599564928113013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4748303715986147294945437400872143471443121498737167888325204599564928113013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23741518579930736474727187004360717357215607493685839441626022997824640565065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4748303715986147294945437400872143471443121498737167888325204599564928113013 + (7738735608216815809457296949761650538940537916896524218936803090599514415 : Int) * 5) * (23741518579930736474727187004360717357215607493685839441626022997824640565065 : Int) = (4786997394027231373992723885620951724137824188321650509419888615017925685088 : Int) * 5 * 4748303715986147294945437400872143471443121498737167888325204599564928113013 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH3)) = N3.frac (4786997394027231373992723885620951724137824188321650509419888615017925685088) (23741518579930736474727187004360717357215607493685839441626022997824640565065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23741518579930736474727187004360717357215607493685839441626022997824640565065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23741518579930736474727187004360717357215607493685839441626022997824640565065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4786997394027231373992723885620951724137824188321650509419888615017925685088 : Int) * 23741518579930736474727187004360717357215607493685839441626022997824640565065 = (4786997394027231373992723885620951724137824188321650509419888615017925685088 : Int) * 23741518579930736474727187004360717357215607493685839441626022997824640565065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH3)) = q11EdgeS005G003082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 2 3 q11EdgeS005G003082E0LogH3 q11EdgeS005G003082E0LogH2 q11EdgeS005G003082E0LogH3_exact hBridge32
theorem q11EdgeS005G003082E0LogH1_exact : hsum (q11EdgeS005G003082E0LogY ^ 2) 1 5 = q11EdgeS005G003082E0LogH1 := by
  have hBridge1 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge8 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogH1 = N3.frac (94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289) (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355) := by simp only [q11EdgeS005G003082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E0LogH2 = N3.frac (4786997394027231373992723885620951724137824188321650509419888615017925685088) (23741518579930736474727187004360717357215607493685839441626022997824640565065) := by simp only [q11EdgeS005G003082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23741518579930736474727187004360717357215607493685839441626022997824640565065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (93797460986090454159768084286290524004213843643052243849249719389434635424250800327676907044695666785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44675981050232620675161 : Int) * (4786997394027231373992723885620951724137824188321650509419888615017925685088 : Int) * (93797460986090454159768084286290524004213843643052243849249719389434635424250800327676907044695666785 : Int) = (213863804863073526614256957262921755837120858155486017146870689410586727397366642659382894029699168 : Int) * 3950777650144909093990489 * 23741518579930736474727187004360717357215607493685839441626022997824640565065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH2) = N3.frac (213863804863073526614256957262921755837120858155486017146870689410586727397366642659382894029699168) (93797460986090454159768084286290524004213843643052243849249719389434635424250800327676907044695666785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93797460986090454159768084286290524004213843643052243849249719389434635424250800327676907044695666785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 93797460986090454159768084286290524004213843643052243849249719389434635424250800327676907044695666785 + (213863804863073526614256957262921755837120858155486017146870689410586727397366642659382894029699168 : Int) * 3) * (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 : Int) = (94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289 : Int) * 3 * 93797460986090454159768084286290524004213843643052243849249719389434635424250800327676907044695666785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH2)) = N3.frac (94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289) (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289 : Int) * 281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 = (94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289 : Int) * 281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH2)) = q11EdgeS005G003082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 1 4 q11EdgeS005G003082E0LogH2 q11EdgeS005G003082E0LogH1 q11EdgeS005G003082E0LogH2_exact hBridge32
theorem q11EdgeS005G003082E0LogH0_exact : hsum (q11EdgeS005G003082E0LogY ^ 2) 0 6 = q11EdgeS005G003082E0LogH0 := by
  have hBridge1 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge8 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E0LogH0 = N3.frac (371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708) (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865) := by simp only [q11EdgeS005G003082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E0LogH1 = N3.frac (94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289) (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355) := by simp only [q11EdgeS005G003082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44675981050232620675161 : Int) * (94439052400679674739610855158079289271725206217518701900690331457666395606442900255655055726784764289 : Int) * (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) = (1406385771818230210639343137749954411966113532478522481864473795194401882070304501321385832161865188458522824956878474041843 : Int) * 3950777650144909093990489 * 281392382958271362479304252858871572012641530929156731547749158168303906272752400983030721134087000355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH1) = N3.frac (1406385771818230210639343137749954411966113532478522481864473795194401882070304501321385832161865188458522824956878474041843) (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 + (1406385771818230210639343137749954411966113532478522481864473795194401882070304501321385832161865188458522824956878474041843 : Int) * 1) * (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) = (371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708 : Int) * 1 * 370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH1)) = N3.frac (371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708) (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708 : Int) * 370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 = (371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708 : Int) * 370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082E0LogY ^ 2) * q11EdgeS005G003082E0LogH1)) = q11EdgeS005G003082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 0 5 q11EdgeS005G003082E0LogH1 q11EdgeS005G003082E0LogH0 q11EdgeS005G003082E0LogH1_exact hBridge32
theorem q11EdgeS005G003082E0LogP0_exact : (q11EdgeS005G003082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082E0LogP0 := by
  have hBridge1 : q11EdgeS005G003082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082E0LogP1_exact : (q11EdgeS005G003082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082E0LogP1 := by
  have hBridge1 : q11EdgeS005G003082E0LogP1 = N3.frac (44675981050232620675161) (3950777650144909093990489) := by simp only [q11EdgeS005G003082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge10 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (44675981050232620675161 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1 * 3950777650144909093990489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogP0 * (q11EdgeS005G003082E0LogY ^ 2)) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44675981050232620675161 : Int) * 3950777650144909093990489 = (44675981050232620675161 : Int) * 3950777650144909093990489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E0LogP0 * (q11EdgeS005G003082E0LogY ^ 2)) = q11EdgeS005G003082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 0 q11EdgeS005G003082E0LogP0 q11EdgeS005G003082E0LogP1 q11EdgeS005G003082E0LogP0_exact hBridge19
theorem q11EdgeS005G003082E0LogP2_exact : (q11EdgeS005G003082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082E0LogP2 := by
  have hBridge1 : q11EdgeS005G003082E0LogP2 = N3.frac (1995943282800744216250716195776612359482375921) (15608644040884529719659745153062844375214022459121) := by simp only [q11EdgeS005G003082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E0LogP1 = N3.frac (44675981050232620675161) (3950777650144909093990489) := by simp only [q11EdgeS005G003082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge10 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge9.trans hBridge8
  have hInt11 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15608644040884529719659745153062844375214022459121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44675981050232620675161 : Int) * (44675981050232620675161 : Int) * (15608644040884529719659745153062844375214022459121 : Int) = (1995943282800744216250716195776612359482375921 : Int) * 3950777650144909093990489 * 3950777650144909093990489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogP1 * (q11EdgeS005G003082E0LogY ^ 2)) = N3.frac (1995943282800744216250716195776612359482375921) (15608644040884529719659745153062844375214022459121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15608644040884529719659745153062844375214022459121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15608644040884529719659745153062844375214022459121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1995943282800744216250716195776612359482375921 : Int) * 15608644040884529719659745153062844375214022459121 = (1995943282800744216250716195776612359482375921 : Int) * 15608644040884529719659745153062844375214022459121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E0LogP1 * (q11EdgeS005G003082E0LogY ^ 2)) = q11EdgeS005G003082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 1 q11EdgeS005G003082E0LogP1 q11EdgeS005G003082E0LogP2 q11EdgeS005G003082E0LogP1_exact hBridge19
theorem q11EdgeS005G003082E0LogP3_exact : (q11EdgeS005G003082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082E0LogP3 := by
  have hBridge1 : q11EdgeS005G003082E0LogP3 = N3.frac (89170724279745137205142270690061531194941767479368464577223429198281) (61666282025794120713577109102235629499261318165417764783444215578765300169) := by simp only [q11EdgeS005G003082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E0LogP2 = N3.frac (1995943282800744216250716195776612359482375921) (15608644040884529719659745153062844375214022459121) := by simp only [q11EdgeS005G003082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge10 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge9.trans hBridge8
  have hInt11 : (15608644040884529719659745153062844375214022459121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61666282025794120713577109102235629499261318165417764783444215578765300169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1995943282800744216250716195776612359482375921 : Int) * (44675981050232620675161 : Int) * (61666282025794120713577109102235629499261318165417764783444215578765300169 : Int) = (89170724279745137205142270690061531194941767479368464577223429198281 : Int) * 15608644040884529719659745153062844375214022459121 * 3950777650144909093990489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogP2 * (q11EdgeS005G003082E0LogY ^ 2)) = N3.frac (89170724279745137205142270690061531194941767479368464577223429198281) (61666282025794120713577109102235629499261318165417764783444215578765300169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61666282025794120713577109102235629499261318165417764783444215578765300169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61666282025794120713577109102235629499261318165417764783444215578765300169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89170724279745137205142270690061531194941767479368464577223429198281 : Int) * 61666282025794120713577109102235629499261318165417764783444215578765300169 = (89170724279745137205142270690061531194941767479368464577223429198281 : Int) * 61666282025794120713577109102235629499261318165417764783444215578765300169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E0LogP2 * (q11EdgeS005G003082E0LogY ^ 2)) = q11EdgeS005G003082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 2 q11EdgeS005G003082E0LogP2 q11EdgeS005G003082E0LogP3 q11EdgeS005G003082E0LogP2_exact hBridge19
theorem q11EdgeS005G003082E0LogP4_exact : (q11EdgeS005G003082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082E0LogP4 := by
  have hBridge1 : q11EdgeS005G003082E0LogP4 = N3.frac (3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241) (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641) := by simp only [q11EdgeS005G003082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E0LogP3 = N3.frac (89170724279745137205142270690061531194941767479368464577223429198281) (61666282025794120713577109102235629499261318165417764783444215578765300169) := by simp only [q11EdgeS005G003082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge10 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge9.trans hBridge8
  have hInt11 : (61666282025794120713577109102235629499261318165417764783444215578765300169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89170724279745137205142270690061531194941767479368464577223429198281 : Int) * (44675981050232620675161 : Int) * (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 : Int) = (3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241 : Int) * 61666282025794120713577109102235629499261318165417764783444215578765300169 * 3950777650144909093990489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogP3 * (q11EdgeS005G003082E0LogY ^ 2)) = N3.frac (3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241) (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241 : Int) * 243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 = (3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241 : Int) * 243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E0LogP3 * (q11EdgeS005G003082E0LogY ^ 2)) = q11EdgeS005G003082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 3 q11EdgeS005G003082E0LogP3 q11EdgeS005G003082E0LogP4 q11EdgeS005G003082E0LogP3_exact hBridge19
theorem q11EdgeS005G003082E0LogP5_exact : (q11EdgeS005G003082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082E0LogP5 := by
  have hBridge1 : q11EdgeS005G003082E0LogP5 = N3.frac (177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801) (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449) := by simp only [q11EdgeS005G003082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E0LogP4 = N3.frac (3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241) (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641) := by simp only [q11EdgeS005G003082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge10 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge9.trans hBridge8
  have hInt11 : (243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3983789588157411602693135737156826166568184994520972606478759549846264275097901807160598241 : Int) * (44675981050232620675161 : Int) * (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 : Int) = (177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801 : Int) * 243629768795040140674722296847507854556399593878057776231817452959570481621430650201758200116092641 * 3950777650144909093990489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogP4 * (q11EdgeS005G003082E0LogY ^ 2)) = N3.frac (177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801) (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801 : Int) * 962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 = (177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801 : Int) * 962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E0LogP4 * (q11EdgeS005G003082E0LogY ^ 2)) = q11EdgeS005G003082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 4 q11EdgeS005G003082E0LogP4 q11EdgeS005G003082E0LogP5 q11EdgeS005G003082E0LogP4_exact hBridge19
theorem q11EdgeS005G003082E0LogP6_exact : (q11EdgeS005G003082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082E0LogP6 := by
  have hBridge1 : q11EdgeS005G003082E0LogP6 = N3.frac (7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961) (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561) := by simp only [q11EdgeS005G003082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E0LogP5 = N3.frac (177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801) (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449) := by simp only [q11EdgeS005G003082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge10 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge9.trans hBridge8
  have hInt11 : (962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (177979708148634537002665200375260799016822014685520328634381986609931708176856862460894549479335513437178088991801 : Int) * (44675981050232620675161 : Int) * (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 : Int) = (7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961 : Int) * 962527045465416187695750346089596419940688315558842477591516994328630605961702135167880979376752482464098407186073096891449 * 3950777650144909093990489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E0LogP5 * (q11EdgeS005G003082E0LogY ^ 2)) = N3.frac (7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961) (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961 : Int) * 3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 = (7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961 : Int) * 3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E0LogP5 * (q11EdgeS005G003082E0LogY ^ 2)) = q11EdgeS005G003082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0LogY ^ 2) 5 q11EdgeS005G003082E0LogP5 q11EdgeS005G003082E0LogP6 q11EdgeS005G003082E0LogP5_exact hBridge19
def q11EdgeS005G003082E0LogPositive : QI := ⟨((161189455783 : Rat) / 137438953472), ((1289515646267 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082E0LogPositive_exact : logPos q11EdgeS005G003082E0LogArgument q11EdgeS005G003082E0LogK = q11EdgeS005G003082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082E0LogArgument q11EdgeS005G003082E0LogK q11EdgeS005G003082E0LogDown q11EdgeS005G003082E0LogUp q11EdgeS005G003082E0LogY q11EdgeS005G003082E0LogH0 q11EdgeS005G003082E0LogP6 q11EdgeS005G003082E0LogPositive
    q11EdgeS005G003082E0LogDown_exact q11EdgeS005G003082E0LogUp_exact q11EdgeS005G003082E0LogY_exact q11EdgeS005G003082E0LogH0_exact q11EdgeS005G003082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E0LogDown = N3.frac (888144693157) (1099511627776) := by simp only [q11EdgeS005G003082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082E0LogUp = N3.frac (444072346579) (549755813888) := by simp only [q11EdgeS005G003082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082E0LogY = N3.frac (-211366934619) (1987656320933) := by simp only [q11EdgeS005G003082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082E0LogH0 = N3.frac (371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708) (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865) := by simp only [q11EdgeS005G003082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082E0LogP6 = N3.frac (7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961) (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561) := by simp only [q11EdgeS005G003082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (888144693157 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1987656320933 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-211366934619 : Int) * 1 < (0 : Int) * 1987656320933 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G003082E0LogY) = N3.frac (211366934619) (1987656320933) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-211366934619) (1987656320933))
  have hInt18 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-211366934619 : Int) * (371979298276003462473503226382244576089131115022632876354598516611717185177325626540955562892211570937136409591595020777249708 : Int) * (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 : Int) = (-78624124018325523269254576470621445216698747105507411881682335720663211688694501626355365587622425658584992045231069248550885593472841252 : Int) * 1987656320933 * 370572912504185232262863883244494621677165001490154353872734042816522783295255322039634177060049705748677886766638142303207865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0) = N3.frac (-78624124018325523269254576470621445216698747105507411881682335720663211688694501626355365587622425658584992045231069248550885593472841252) (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78624124018325523269254576470621445216698747105507411881682335720663211688694501626355365587622425658584992045231069248550885593472841252 : Int) * (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 : Int) = (-157248248036651046538509152941242890433397494211014823763364671441326423377389003252710731175244851317169984090462138497101771186945682504 : Int) * 1 * 736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) = N3.frac (-157248248036651046538509152941242890433397494211014823763364671441326423377389003252710731175244851317169984090462138497101771186945682504) (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7558520994888020225577387271866947210642716217646388443757647484575286278317447365666199881599776699700679149438684161251117597030336567840546936344622598367413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (211366934619 : Int) * (7951418068574328918381087390797406961851131476941877373512136008184183275146566011369583726327590170971296617426316036190918490413354961 : Int) * (7558520994888020225577387271866947210642716217646388443757647484575286278317447365666199881599776699700679149438684161251117597030336567840546936344622598367413 : Int) = (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859 : Int) * 1987656320933 * 3802730338884779044396311140673045990362541301223612646333153251335952432068841632816064820593526058914913085412608077316482087252417349712671428561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) = N3.frac (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859) (7558520994888020225577387271866947210642716217646388443757647484575286278317447365666199881599776699700679149438684161251117597030336567840546936344622598367413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1987656320933 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-211366934619 : Int) * (-211366934619 : Int) * (3950777650144909093990489 : Int) = (44675981050232620675161 : Int) * 1987656320933 * 1987656320933 := by decide +kernel
  have hBridge37 : (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) = N3.frac (44675981050232620675161) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G003082E0LogY ^ 2) = (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogY) := pow_two q11EdgeS005G003082E0LogY
  have hBridge39 : (q11EdgeS005G003082E0LogY ^ 2) = N3.frac (44675981050232620675161) (3950777650144909093990489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3950777650144909093990489 - (44675981050232620675161 : Int) * 1) * (3950777650144909093990489 : Int) = (3906101669094676473315328 : Int) * 1 * 3950777650144909093990489 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2)) = N3.frac (3906101669094676473315328) (3950777650144909093990489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7558520994888020225577387271866947210642716217646388443757647484575286278317447365666199881599776699700679149438684161251117597030336567840546936344622598367413 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3950777650144909093990489 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7473048115713709616311625722909252584629660056237478678078306158850610194899791919661102847085123107367933393226458622234270874136490063342875144258222372683776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3906101669094676473315328 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859 : Int) * 3950777650144909093990489 * (7473048115713709616311625722909252584629660056237478678078306158850610194899791919661102847085123107367933393226458622234270874136490063342875144258222372683776 : Int) = (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859 : Int) * 7558520994888020225577387271866947210642716217646388443757647484575286278317447365666199881599776699700679149438684161251117597030336567840546936344622598367413 * (3906101669094676473315328 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))) = N3.frac (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859) (7473048115713709616311625722909252584629660056237478678078306158850610194899791919661102847085123107367933393226458622234270874136490063342875144258222372683776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7473048115713709616311625722909252584629660056237478678078306158850610194899791919661102847085123107367933393226458622234270874136490063342875144258222372683776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859 : Int) * (3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 : Int) = (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859 : Int) * 1 * 7473048115713709616311625722909252584629660056237478678078306158850610194899791919661102847085123107367933393226458622234270874136490063342875144258222372683776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2)))) = N3.frac (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859) (3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G003082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G003082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G003082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G003082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((444072346579 : Int) * 1099511627776 - (888144693157 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G003082E0LogUp - q11EdgeS005G003082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (888144693157 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (888144693157 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (888144693157 : Int) = (1 : Int) * 1099511627776 * (888144693157 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082E0LogUp - q11EdgeS005G003082E0LogDown) / q11EdgeS005G003082E0LogDown) = N3.frac (1) (888144693157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-157248248036651046538509152941242890433397494211014823763364671441326423377389003252710731175244851317169984090462138497101771186945682504 : Int) * 3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 - (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859 : Int) * 736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045) * (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) = (-307113822059735224549161717119273363538988644695177722360297094725737355201578622132855876252486368403563563147449890615351576065306066419583255415332426905831371 : Int) * 736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 * 3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) = N3.frac (-307113822059735224549161717119273363538988644695177722360297094725737355201578622132855876252486368403563563147449890615351576065306066419583255415332426905831371) (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G003082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-307113822059735224549161717119273363538988644695177722360297094725737355201578622132855876252486368403563563147449890615351576065306066419583255415332426905831371 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880) * (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 : Int) = (160899757109130490128672437842308382140370880933948735756629042716316996398256203418410215976055694008148976245325916766908152999625042021676235556024090094897504079307384852517 : Int) * 1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) + ((q11EdgeS005G003082E0LogK : Rat) * L2.lo)) = N3.frac (160899757109130490128672437842308382140370880933948735756629042716316996398256203418410215976055694008148976245325916766908152999625042021676235556024090094897504079307384852517) (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-157248248036651046538509152941242890433397494211014823763364671441326423377389003252710731175244851317169984090462138497101771186945682504 : Int) * 3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 + (1680666863028685439033256285856800819580323534097946700870255094044901915227817505767522414127930140643517083861203997671597106364757776326126294859 : Int) * 736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045) * (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) = (-307113822058441111064629629331217756198878908064100873239041675766067258779164047658130456773045376144685056939154382460778448987098936647682391927561309658789941 : Int) * 736571591905495330724354120531913843049739496919509665640970308046672972588620423680187377984385504342526308739469137055303855909849738045 * 3736524057856854808155812861454626292314830028118739339039153079425305097449895959830551423542561553683966696613229311117135437068245031671437572129111186341888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) = N3.frac (-307113822058441111064629629331217756198878908064100873239041675766067258779164047658130456773045376144685056939154382460778448987098936647682391927561309658789941) (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (888144693157 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-307113822058441111064629629331217756198878908064100873239041675766067258779164047658130456773045376144685056939154382460778448987098936647682391927561309658789941 : Int) * 888144693157 + (1 : Int) * 1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880) * (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) = (-307113822056821373004650487817929152070414313079044459522260216945825921255571084555986339432135772943868454755572882824013972095935354283790935441582459366914101 : Int) * 1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 * 888144693157 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) + ((q11EdgeS005G003082E0LogUp - q11EdgeS005G003082E0LogDown) / q11EdgeS005G003082E0LogDown)) = N3.frac (-307113822056821373004650487817929152070414313079044459522260216945825921255571084555986339432135772943868454755572882824013972095935354283790935441582459366914101) (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G003082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-307113822056821373004650487817929152070414313079044459522260216945825921255571084555986339432135772943868454755572882824013972095935354283790935441582459366914101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880) * (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 : Int) = (160899757109408376666928925958181145742709128950254022648863777909718606127743401813951123048636700568356785024852129477066907188712232526260787773535507122686074190633546772443 : Int) * 1438561762274889101139987951660031122541209560825714645530073935578742462518209944534762298063886198168327178196093284780097143271274337193503465269707806741626880 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) + ((q11EdgeS005G003082E0LogUp - q11EdgeS005G003082E0LogDown) / q11EdgeS005G003082E0LogDown)) + ((q11EdgeS005G003082E0LogK : Rat) * L2.hi)) = N3.frac (160899757109408376666928925958181145742709128950254022648863777909718606127743401813951123048636700568356785024852129477066907188712232526260787773535507122686074190633546772443) (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1289515646264 : Int) * 137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 ≤ (160899757109130490128672437842308382140370880933948735756629042716316996398256203418410215976055694008148976245325916766908152999625042021676235556024090094897504079307384852517 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (160899757109130490128672437842308382140370880933948735756629042716316996398256203418410215976055694008148976245325916766908152999625042021676235556024090094897504079307384852517 : Int) * 1099511627776 < ((1289515646264 : Int)+1) * 137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) + ((q11EdgeS005G003082E0LogK : Rat) * L2.lo))) = N3.frac (1289515646264) 1099511627776 := root129_rdn_cert (1289515646264 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1289515646267 : Int)-1) * 137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 < (160899757109408376666928925958181145742709128950254022648863777909718606127743401813951123048636700568356785024852129477066907188712232526260787773535507122686074190633546772443 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (160899757109408376666928925958181145742709128950254022648863777909718606127743401813951123048636700568356785024852129477066907188712232526260787773535507122686074190633546772443 : Int) * 1099511627776 ≤ (1289515646267 : Int) * 137191940524567518342970652738574135069008785326549019387252229268907781841107363179661016279591197792847364253625229337701525046470102042532297636957913088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) + ((q11EdgeS005G003082E0LogUp - q11EdgeS005G003082E0LogDown) / q11EdgeS005G003082E0LogDown)) + ((q11EdgeS005G003082E0LogK : Rat) * L2.hi))) = N3.frac (1289515646267) 1099511627776 := root129_rup_cert (1289515646267 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G003082E0LogPositive.lo = N3.frac (161189455783) (137438953472) := by simp only [q11EdgeS005G003082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G003082E0LogPositive.hi = N3.frac (1289515646267) (1099511627776) := by simp only [q11EdgeS005G003082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1289515646264 : Int) * 137438953472 = (161189455783 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) + ((q11EdgeS005G003082E0LogK : Rat) * L2.lo))) = q11EdgeS005G003082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1289515646267 : Int) * 1099511627776 = (1289515646267 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G003082E0LogY * q11EdgeS005G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E0LogY) * q11EdgeS005G003082E0LogP6) / ((1 : Rat) - (q11EdgeS005G003082E0LogY ^ 2))))) + ((q11EdgeS005G003082E0LogUp - q11EdgeS005G003082E0LogDown) / q11EdgeS005G003082E0LogDown)) + ((q11EdgeS005G003082E0LogK : Rat) * L2.hi))) = q11EdgeS005G003082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G003082E0LogValue : QI := ⟨((161189455783 : Rat) / 137438953472), ((1289515646267 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082E0LogValue_exact : logI q11EdgeS005G003082E0LogArgument = q11EdgeS005G003082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082E0LogArgument q11EdgeS005G003082E0LogK q11EdgeS005G003082E0LogPositive q11EdgeS005G003082E0LogValue q11EdgeS005G003082E0LogK_exact q11EdgeS005G003082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E0LogArgument = N3.frac (217402404617526283778013099733135112529947201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (217402404617526283778013099733135112529947201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082E0LogPositive.lo = N3.frac (161189455783) (137438953472) := by simp only [q11EdgeS005G003082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082E0LogPositive.hi = N3.frac (1289515646267) (1099511627776) := by simp only [q11EdgeS005G003082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082E0LogValue.lo = N3.frac (161189455783) (137438953472) := by simp only [q11EdgeS005G003082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082E0LogValue.hi = N3.frac (1289515646267) (1099511627776) := by simp only [q11EdgeS005G003082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (161189455783 : Int) * 137438953472 = (161189455783 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082E0LogPositive.lo = q11EdgeS005G003082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1289515646267 : Int) * 1099511627776 = (1289515646267 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082E0LogPositive.hi = q11EdgeS005G003082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082E0AtanMagnitude : Rat := ((11550944818861006287649 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082E0AtanReduced : Rat := ((9163955391050000000000 : Rat) / 11550944818861006287649)
def q11EdgeS005G003082E0AtanRatio : Rat := ((2002987107616981137053 : Rat) / 73695645448594025150596)
def q11EdgeS005G003082E0AtanDown : Rat := ((29883822873 : Rat) / 1099511627776)
def q11EdgeS005G003082E0AtanUp : Rat := ((14941911437 : Rat) / 549755813888)
def q11EdgeS005G003082E0AtanIndex : Nat := 3
theorem q11EdgeS005G003082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082E0AtanArgument = q11EdgeS005G003082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082E0AtanArgument = N3.frac (11550944818861006287649) (9163955391050000000000) := by simp only [q11EdgeS005G003082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (11550944818861006287649 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082E0AtanMagnitude = N3.frac (11550944818861006287649) (9163955391050000000000) := by simp only [q11EdgeS005G003082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11550944818861006287649 : Int) * 9163955391050000000000 = (11550944818861006287649 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082E0AtanArgument = q11EdgeS005G003082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082E0AtanMagnitude = q11EdgeS005G003082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G003082E0AtanMagnitude = N3.frac (11550944818861006287649) (9163955391050000000000) := by simp only [q11EdgeS005G003082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9163955391050000000000 < (11550944818861006287649 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9163955391050000000000 * (11550944818861006287649 : Int) = (9163955391050000000000 : Int) * 1 * (11550944818861006287649 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G003082E0AtanMagnitude) = N3.frac (9163955391050000000000) (11550944818861006287649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G003082E0AtanReduced = N3.frac (9163955391050000000000) (11550944818861006287649) := by simp only [q11EdgeS005G003082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9163955391050000000000 : Int) * 11550944818861006287649 = (9163955391050000000000 : Int) * 11550944818861006287649 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G003082E0AtanMagnitude) = q11EdgeS005G003082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G003082E0AtanIndex_exact : atIdx q11EdgeS005G003082E0AtanReduced = q11EdgeS005G003082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G003082E0AtanReduced = N3.frac (9163955391050000000000) (11550944818861006287649) := by simp only [q11EdgeS005G003082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (11550944818861006287649 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 11550944818861006287649 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (11550944818861006287649 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 11550944818861006287649 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (11550944818861006287649 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 11550944818861006287649 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G003082E0AtanIndex]
theorem q11EdgeS005G003082E0AtanRatio_exact : (q11EdgeS005G003082E0AtanReduced - (q11EdgeS005G003082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082E0AtanReduced * ((q11EdgeS005G003082E0AtanIndex : Rat) / 4)) = q11EdgeS005G003082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G003082E0AtanReduced = N3.frac (9163955391050000000000) (11550944818861006287649) := by simp only [q11EdgeS005G003082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G003082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G003082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46203779275444025150596 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9163955391050000000000 : Int) * 4 - (3 : Int) * 11550944818861006287649) * (46203779275444025150596 : Int) = (2002987107616981137053 : Int) * 11550944818861006287649 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082E0AtanReduced - ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2002987107616981137053) (46203779275444025150596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9163955391050000000000 : Int) * (3 : Int) * (11550944818861006287649 : Int) = (6872966543287500000000 : Int) * 11550944818861006287649 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082E0AtanReduced * ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (6872966543287500000000) (11550944818861006287649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11550944818861006287649 + (6872966543287500000000 : Int) * 1) * (11550944818861006287649 : Int) = (18423911362148506287649 : Int) * 1 * 11550944818861006287649 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082E0AtanReduced * ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18423911362148506287649) (11550944818861006287649) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46203779275444025150596 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11550944818861006287649 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (73695645448594025150596 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18423911362148506287649 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2002987107616981137053 : Int) * 11550944818861006287649 * (73695645448594025150596 : Int) = (2002987107616981137053 : Int) * 46203779275444025150596 * (18423911362148506287649 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082E0AtanReduced - ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082E0AtanReduced * ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2002987107616981137053) (73695645448594025150596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082E0AtanRatio = N3.frac (2002987107616981137053) (73695645448594025150596) := by simp only [q11EdgeS005G003082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (73695645448594025150596 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (73695645448594025150596 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2002987107616981137053 : Int) * 73695645448594025150596 = (2002987107616981137053 : Int) * 73695645448594025150596 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082E0AtanReduced - ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082E0AtanReduced * ((q11EdgeS005G003082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082E0AtanDown_exact : rdn q11EdgeS005G003082E0AtanRatio = q11EdgeS005G003082E0AtanDown := by
  have hBridge1 : q11EdgeS005G003082E0AtanRatio = N3.frac (2002987107616981137053) (73695645448594025150596) := by simp only [q11EdgeS005G003082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (73695645448594025150596 : Nat) := by decide +kernel
  have hInt3 : (29883822873 : Int) * 73695645448594025150596 ≤ (2002987107616981137053 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2002987107616981137053 : Int) * 1099511627776 < ((29883822873 : Int)+1) * 73695645448594025150596 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082E0AtanRatio) = N3.frac (29883822873) 1099511627776 := root129_rdn_cert (29883822873 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29883822873 : Int) * 1099511627776 = (29883822873 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082E0AtanRatio) = q11EdgeS005G003082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082E0AtanUp_exact : rup q11EdgeS005G003082E0AtanRatio = q11EdgeS005G003082E0AtanUp := by
  have hBridge1 : q11EdgeS005G003082E0AtanRatio = N3.frac (2002987107616981137053) (73695645448594025150596) := by simp only [q11EdgeS005G003082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (73695645448594025150596 : Nat) := by decide +kernel
  have hInt3 : ((29883822874 : Int)-1) * 73695645448594025150596 < (2002987107616981137053 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2002987107616981137053 : Int) * 1099511627776 ≤ (29883822874 : Int) * 73695645448594025150596 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082E0AtanRatio) = N3.frac (29883822874) 1099511627776 := root129_rup_cert (29883822874 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082E0AtanUp = N3.frac (14941911437) (549755813888) := by simp only [q11EdgeS005G003082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29883822874 : Int) * 549755813888 = (14941911437 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082E0AtanRatio) = q11EdgeS005G003082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082E0AtanH0 : Rat := ((993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G003082E0AtanH1 : Rat := ((821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G003082E0AtanH2 : Rat := ((135975480108290733344823971005024874400095006700856500994962748333954642157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G003082E0AtanH3 : Rat := ((16067286822331291790262313971503945315508574678311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G003082E0AtanH4 : Rat := ((13290146629935377380000775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082E0AtanP1 : Rat := ((893042869504837974129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082E0AtanP2 : Rat := ((797525566773435066847481252324672873308641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082E0AtanP3 : Rat := ((712224520654820716528664917281348908315918006254804799790148689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082E0AtanP4 : Rat := ((636047029657288835501772445498614891469856919865164630840113388859552849486445266881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082E0AtanP5 : Rat := ((568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082E0AtanP6 : Rat := ((507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082E0AtanH6_exact : hsum (-q11EdgeS005G003082E0AtanDown ^ 2) 6 0 = q11EdgeS005G003082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge8 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (-893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082E0AtanH5_exact : hsum (-q11EdgeS005G003082E0AtanDown ^ 2) 5 1 = q11EdgeS005G003082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge8 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (-893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-893042869504837974129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH6)) = q11EdgeS005G003082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E0AtanDown ^ 2) 5 0 q11EdgeS005G003082E0AtanH6 q11EdgeS005G003082E0AtanH5 q11EdgeS005G003082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02a7886d87f413b5 : q11EdgeS005G003082E0AtanH4 = N3.frac (13290146629935377380000775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanH4_exact : hsum (-q11EdgeS005G003082E0AtanDown ^ 2) 4 2 = q11EdgeS005G003082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge8 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (-893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E0AtanH4 = N3.frac (13290146629935377380000775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02a7886d87f413b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-893042869504837974129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-893042869504837974129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH5) = N3.frac (-893042869504837974129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-893042869504837974129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290146629935377380000775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH5)) = N3.frac (13290146629935377380000775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290146629935377380000775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290146629935377380000775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH5)) = q11EdgeS005G003082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E0AtanDown ^ 2) 4 1 q11EdgeS005G003082E0AtanH5 q11EdgeS005G003082E0AtanH4 q11EdgeS005G003082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67f70d5654cebb27 : q11EdgeS005G003082E0AtanH3 = N3.frac (16067286822331291790262313971503945315508574678311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanH3_exact : hsum (-q11EdgeS005G003082E0AtanDown ^ 2) 3 3 = q11EdgeS005G003082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge8 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (-893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E0AtanH3 = N3.frac (16067286822331291790262313971503945315508574678311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67f70d5654cebb27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E0AtanH4 = N3.frac (13290146629935377380000775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02a7886d87f413b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-893042869504837974129 : Int) * (13290146629935377380000775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1318741186948615711174169767881128672383327775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH4) = N3.frac (-1318741186948615711174169767881128672383327775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1318741186948615711174169767881128672383327775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067286822331291790262313971503945315508574678311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH4)) = N3.frac (16067286822331291790262313971503945315508574678311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067286822331291790262313971503945315508574678311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067286822331291790262313971503945315508574678311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH4)) = q11EdgeS005G003082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E0AtanDown ^ 2) 3 2 q11EdgeS005G003082E0AtanH4 q11EdgeS005G003082E0AtanH3 q11EdgeS005G003082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d295230bedeb6cbc : q11EdgeS005G003082E0AtanH2 = N3.frac (135975480108290733344823971005024874400095006700856500994962748333954642157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanH2_exact : hsum (-q11EdgeS005G003082E0AtanDown ^ 2) 2 4 = q11EdgeS005G003082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge8 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (-893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E0AtanH2 = N3.frac (135975480108290733344823971005024874400095006700856500994962748333954642157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d295230bedeb6cbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E0AtanH3 = N3.frac (16067286822331291790262313971503945315508574678311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67f70d5654cebb27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-893042869504837974129 : Int) * (16067286822331291790262313971503945315508574678311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-14348775928972006617987310435970263724250671713231756080185833115416119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH3) = N3.frac (-14348775928972006617987310435970263724250671713231756080185833115416119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-14348775928972006617987310435970263724250671713231756080185833115416119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135975480108290733344823971005024874400095006700856500994962748333954642157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH3)) = N3.frac (135975480108290733344823971005024874400095006700856500994962748333954642157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135975480108290733344823971005024874400095006700856500994962748333954642157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135975480108290733344823971005024874400095006700856500994962748333954642157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH3)) = q11EdgeS005G003082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E0AtanDown ^ 2) 2 3 q11EdgeS005G003082E0AtanH3 q11EdgeS005G003082E0AtanH2 q11EdgeS005G003082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ee6bdcab8fa190d : q11EdgeS005G003082E0AtanH1 = N3.frac (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanH1_exact : hsum (-q11EdgeS005G003082E0AtanDown ^ 2) 1 5 = q11EdgeS005G003082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge8 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (-893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E0AtanH1 = N3.frac (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ee6bdcab8fa190d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E0AtanH2 = N3.frac (135975480108290733344823971005024874400095006700856500994962748333954642157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d295230bedeb6cbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-893042869504837974129 : Int) * (135975480108290733344823971005024874400095006700856500994962748333954642157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-121431932938205973101463196725044908760919292328103751793831963211716290450491359922515018756253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH2) = N3.frac (-121431932938205973101463196725044908760919292328103751793831963211716290450491359922515018756253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-121431932938205973101463196725044908760919292328103751793831963211716290450491359922515018756253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH2)) = N3.frac (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH2)) = q11EdgeS005G003082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E0AtanDown ^ 2) 1 4 q11EdgeS005G003082E0AtanH2 q11EdgeS005G003082E0AtanH1 q11EdgeS005G003082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc6b41149bfbb2fb : q11EdgeS005G003082E0AtanH0 = N3.frac (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanH0_exact : hsum (-q11EdgeS005G003082E0AtanDown ^ 2) 0 6 = q11EdgeS005G003082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge8 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (-893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E0AtanH0 = N3.frac (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc6b41149bfbb2fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E0AtanH1 = N3.frac (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ee6bdcab8fa190d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-893042869504837974129 : Int) * (821990713030735763802778967285102429395758483230327005174229523121919445554195137679072858414313001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-244690981690432026002209641275215799150346656637836862256111961059886170525313099035426671907131416625970298587382117043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH1) = N3.frac (-244690981690432026002209641275215799150346656637836862256111961059886170525313099035426671907131416625970298587382117043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-244690981690432026002209641275215799150346656637836862256111961059886170525313099035426671907131416625970298587382117043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH1)) = N3.frac (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082E0AtanDown ^ 2)) * q11EdgeS005G003082E0AtanH1)) = q11EdgeS005G003082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E0AtanDown ^ 2) 0 5 q11EdgeS005G003082E0AtanH1 q11EdgeS005G003082E0AtanH0 q11EdgeS005G003082E0AtanH1_exact hBridge33
theorem q11EdgeS005G003082E0AtanP0_exact : (q11EdgeS005G003082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G003082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0fc844b0df17385 : q11EdgeS005G003082E0AtanP1 = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanP1_exact : (q11EdgeS005G003082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G003082E0AtanP1 = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0fc844b0df17385
  have hBridge2 : q11EdgeS005G003082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge10 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (893042869504837974129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E0AtanP0 * (q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (893042869504837974129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (893042869504837974129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E0AtanP0 * (q11EdgeS005G003082E0AtanDown ^ 2)) = q11EdgeS005G003082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0AtanDown ^ 2) 0 q11EdgeS005G003082E0AtanP0 q11EdgeS005G003082E0AtanP1 q11EdgeS005G003082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dcbc1177ec5bed53 : q11EdgeS005G003082E0AtanP2 = N3.frac (797525566773435066847481252324672873308641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanP2_exact : (q11EdgeS005G003082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G003082E0AtanP2 = N3.frac (797525566773435066847481252324672873308641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dcbc1177ec5bed53
  have hBridge2 : q11EdgeS005G003082E0AtanP1 = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0fc844b0df17385
  have hBridge3 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge10 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (893042869504837974129 : Int) * (893042869504837974129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (797525566773435066847481252324672873308641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E0AtanP1 * (q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (797525566773435066847481252324672873308641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (797525566773435066847481252324672873308641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (797525566773435066847481252324672873308641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E0AtanP1 * (q11EdgeS005G003082E0AtanDown ^ 2)) = q11EdgeS005G003082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0AtanDown ^ 2) 1 q11EdgeS005G003082E0AtanP1 q11EdgeS005G003082E0AtanP2 q11EdgeS005G003082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03deed2410278c0e : q11EdgeS005G003082E0AtanP3 = N3.frac (712224520654820716528664917281348908315918006254804799790148689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanP3_exact : (q11EdgeS005G003082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G003082E0AtanP3 = N3.frac (712224520654820716528664917281348908315918006254804799790148689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03deed2410278c0e
  have hBridge2 : q11EdgeS005G003082E0AtanP2 = N3.frac (797525566773435066847481252324672873308641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dcbc1177ec5bed53
  have hBridge3 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge10 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (797525566773435066847481252324672873308641 : Int) * (893042869504837974129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (712224520654820716528664917281348908315918006254804799790148689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E0AtanP2 * (q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (712224520654820716528664917281348908315918006254804799790148689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (712224520654820716528664917281348908315918006254804799790148689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (712224520654820716528664917281348908315918006254804799790148689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E0AtanP2 * (q11EdgeS005G003082E0AtanDown ^ 2)) = q11EdgeS005G003082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0AtanDown ^ 2) 2 q11EdgeS005G003082E0AtanP2 q11EdgeS005G003082E0AtanP3 q11EdgeS005G003082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_acf6bef0d61d6ef9 : q11EdgeS005G003082E0AtanP4 = N3.frac (636047029657288835501772445498614891469856919865164630840113388859552849486445266881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanP4_exact : (q11EdgeS005G003082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G003082E0AtanP4 = N3.frac (636047029657288835501772445498614891469856919865164630840113388859552849486445266881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acf6bef0d61d6ef9
  have hBridge2 : q11EdgeS005G003082E0AtanP3 = N3.frac (712224520654820716528664917281348908315918006254804799790148689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03deed2410278c0e
  have hBridge3 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge10 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (712224520654820716528664917281348908315918006254804799790148689 : Int) * (893042869504837974129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (636047029657288835501772445498614891469856919865164630840113388859552849486445266881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E0AtanP3 * (q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (636047029657288835501772445498614891469856919865164630840113388859552849486445266881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (636047029657288835501772445498614891469856919865164630840113388859552849486445266881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (636047029657288835501772445498614891469856919865164630840113388859552849486445266881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E0AtanP3 * (q11EdgeS005G003082E0AtanDown ^ 2)) = q11EdgeS005G003082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0AtanDown ^ 2) 3 q11EdgeS005G003082E0AtanP3 q11EdgeS005G003082E0AtanP4 q11EdgeS005G003082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_76c6fe3d8d62d1c4 : q11EdgeS005G003082E0AtanP5 = N3.frac (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanP5_exact : (q11EdgeS005G003082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G003082E0AtanP5 = N3.frac (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76c6fe3d8d62d1c4
  have hBridge2 : q11EdgeS005G003082E0AtanP4 = N3.frac (636047029657288835501772445498614891469856919865164630840113388859552849486445266881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acf6bef0d61d6ef9
  have hBridge3 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge10 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (636047029657288835501772445498614891469856919865164630840113388859552849486445266881 : Int) * (893042869504837974129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E0AtanP4 * (q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E0AtanP4 * (q11EdgeS005G003082E0AtanDown ^ 2)) = q11EdgeS005G003082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0AtanDown ^ 2) 4 q11EdgeS005G003082E0AtanP4 q11EdgeS005G003082E0AtanP5 q11EdgeS005G003082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8004c892866a7987 : q11EdgeS005G003082E0AtanP6 = N3.frac (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanP6_exact : (q11EdgeS005G003082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G003082E0AtanP6 = N3.frac (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8004c892866a7987
  have hBridge2 : q11EdgeS005G003082E0AtanP5 = N3.frac (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76c6fe3d8d62d1c4
  have hBridge3 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29883822873 : Int) * (29883822873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893042869504837974129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E0AtanDown ^ 2) = (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanDown) := pow_two q11EdgeS005G003082E0AtanDown
  have hBridge10 : (q11EdgeS005G003082E0AtanDown ^ 2) = N3.frac (893042869504837974129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568017264505174002321125596186553512778639457821083485577002349144834713303005715990425208166844778521649 : Int) * (893042869504837974129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E0AtanP5 * (q11EdgeS005G003082E0AtanDown ^ 2)) = N3.frac (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E0AtanP5 * (q11EdgeS005G003082E0AtanDown ^ 2)) = q11EdgeS005G003082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E0AtanDown ^ 2) 5 q11EdgeS005G003082E0AtanP5 q11EdgeS005G003082E0AtanP6 q11EdgeS005G003082E0AtanP5_exact hBridge19
def q11EdgeS005G003082E0AtanSeries : QI := ⟨((466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303 : Rat) / (5005 * 2 ^ 520)), ((466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G003082E0AtanShifted : QI := ⟨((1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G003082E0AtanPositive : QI := ⟨((1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G003082E0AtanValue : QI := ⟨((494847703455 : Rat) / 549755813888), ((15463990733 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_7bd9da10b519a282 : q11EdgeS005G003082E0AtanSeries.lo = N3.frac (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b822030f1a6aec78 : q11EdgeS005G003082E0AtanSeries.hi = N3.frac (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanSeries_exact : atser q11EdgeS005G003082E0AtanRatio = q11EdgeS005G003082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082E0AtanRatio q11EdgeS005G003082E0AtanDown q11EdgeS005G003082E0AtanUp q11EdgeS005G003082E0AtanH0 q11EdgeS005G003082E0AtanP6 q11EdgeS005G003082E0AtanSeries
    q11EdgeS005G003082E0AtanDown_exact q11EdgeS005G003082E0AtanUp_exact q11EdgeS005G003082E0AtanH0_exact q11EdgeS005G003082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E0AtanDown = N3.frac (29883822873) (1099511627776) := by simp only [q11EdgeS005G003082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082E0AtanUp = N3.frac (14941911437) (549755813888) := by simp only [q11EdgeS005G003082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082E0AtanH0 = N3.frac (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc6b41149bfbb2fb
  have hBridge7 : q11EdgeS005G003082E0AtanP6 = N3.frac (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8004c892866a7987
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29883822873 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29883822873 : Int) * (993921512081769374991526671579884355817786383582613215577547740307089448305958546833378034340945933686196750910920402832717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (29702174416715925494682698929348507159082435349934048496788401067038463699342555124049144222493739573547907669250046719654722277335941 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanH0) = N3.frac (29702174416715925494682698929348507159082435349934048496788401067038463699342555124049144222493739573547907669250046719654722277335941) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29883822873 : Int) * (507263767821989141460159044698210997951651346670961742159505029702514745473860983199932436218354694540886025385851972728418721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15158980587482920497924733478170227202767714661766938915254144820982554536411540073372409669516681643147858039111781833213691591741205433 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanP6) = N3.frac (15158980587482920497924733478170227202767714661766938915254144820982554536411540073372409669516681643147858039111781833213691591741205433) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (15158980587482920497924733478170227202767714661766938915254144820982554536411540073372409669516681643147858039111781833213691591741205433 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15158980587482920497924733478170227202767714661766938915254144820982554536411540073372409669516681643147858039111781833213691591741205433 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanP6) / (13 : Rat)) = N3.frac (15158980587482920497924733478170227202767714661766938915254144820982554536411540073372409669516681643147858039111781833213691591741205433) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29702174416715925494682698929348507159082435349934048496788401067038463699342555124049144222493739573547907669250046719654722277335941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15158980587482920497924733478170227202767714661766938915254144820982554536411540073372409669516681643147858039111781833213691591741205433 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanH0) - ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanP6) / (13 : Rat))) = N3.frac (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29702174416715925494682698929348507159082435349934048496788401067038463699342555124049144222493739573547907669250046719654722277335941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15158980587482920497924733478170227202767714661766938915254144820982554536411540073372409669516681643147858039111781833213691591741205433 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466800432163844616086290662258425799873274966022101920719556165951005905715829933811444231900853529630525334896382165539620408780595167596700757714235717222713 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanH0) + ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanP6) / (13 : Rat))) = N3.frac (466800432163844616086290662258425799873274966022101920719556165951005905715829933811444231900853529630525334896382165539620408780595167596700757714235717222713) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((14941911437 : Int) * 1099511627776 - (29883822873 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082E0AtanUp - q11EdgeS005G003082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((466800432163844616086290662258425799873274966022101920719556165951005905715829933811444231900853529630525334896382165539620408780595167596700757714235717222713 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanH0) + ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G003082E0AtanUp - q11EdgeS005G003082E0AtanDown)) = N3.frac (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082E0AtanSeries.lo = N3.frac (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bd9da10b519a282
  have hBridge52 : q11EdgeS005G003082E0AtanSeries.hi = N3.frac (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b822030f1a6aec78
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanH0) - ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanP6) / (13 : Rat))) = q11EdgeS005G003082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanH0) + ((q11EdgeS005G003082E0AtanDown * q11EdgeS005G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G003082E0AtanUp - q11EdgeS005G003082E0AtanDown)) = q11EdgeS005G003082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d97295d519192eb : q11EdgeS005G003082E0AtanShifted.lo = N3.frac (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_771618037cd79f4f : q11EdgeS005G003082E0AtanShifted.hi = N3.frac (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanShifted_exact : atanS q11EdgeS005G003082E0AtanReduced = q11EdgeS005G003082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082E0AtanReduced q11EdgeS005G003082E0AtanRatio q11EdgeS005G003082E0AtanIndex q11EdgeS005G003082E0AtanSeries q11EdgeS005G003082E0AtanShifted
    q11EdgeS005G003082E0AtanIndex_exact q11EdgeS005G003082E0AtanRatio_exact q11EdgeS005G003082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082E0AtanSeries.lo = N3.frac (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bd9da10b519a282
  have hBridge9 : q11EdgeS005G003082E0AtanSeries.hi = N3.frac (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b822030f1a6aec78
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (466800432163844616074618247206063951089872921243910845773425025661445362751084242299287664907816643774028579450854320674396558090479095585126215188594989039303 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G003082E0AtanSeries.lo) = N3.frac (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (466800432179468967580622203376490694008389763382373654423594346561055986298754919364237158829555661676358112212037099329883048928186884714975595582193699553593 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G003082E0AtanSeries.hi) = N3.frac (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082E0AtanShifted.lo = N3.frac (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d97295d519192eb
  have hBridge21 : q11EdgeS005G003082E0AtanShifted.hi = N3.frac (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_771618037cd79f4f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G003082E0AtanSeries.lo) = q11EdgeS005G003082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G003082E0AtanSeries.hi) = q11EdgeS005G003082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_988d01b92a0ddb76 : q11EdgeS005G003082E0AtanPositive.lo = N3.frac (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9df3c8fd22a9dbd7 : q11EdgeS005G003082E0AtanPositive.hi = N3.frac (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E0AtanPositive_exact : atanP q11EdgeS005G003082E0AtanMagnitude = q11EdgeS005G003082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082E0AtanMagnitude q11EdgeS005G003082E0AtanReduced q11EdgeS005G003082E0AtanShifted q11EdgeS005G003082E0AtanPositive
    q11EdgeS005G003082E0AtanReduced_exact q11EdgeS005G003082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E0AtanMagnitude = N3.frac (11550944818861006287649) (9163955391050000000000) := by simp only [q11EdgeS005G003082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9163955391050000000000 < (11550944818861006287649 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G003082E0AtanShifted.lo = N3.frac (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d97295d519192eb
  have hBridge24 : q11EdgeS005G003082E0AtanShifted.hi = N3.frac (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_771618037cd79f4f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1098786016395882310214208596095629898652486849940350394374673096782598610166977910196719587931889040285387705127227186278947177759862136674196054546524592539339080478774682089 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082E0AtanShifted.hi) = N3.frac (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1098786016394392255938392335537033898579029222749935584654024704797828860970479008651046092091988865937246393647473876201345060711888029887745928073234339718806189538509168151 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082E0AtanShifted.lo) = N3.frac (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G003082E0AtanPositive.lo = N3.frac (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_988d01b92a0ddb76
  have hBridge46 : q11EdgeS005G003082E0AtanPositive.hi = N3.frac (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9df3c8fd22a9dbd7
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082E0AtanShifted.hi) = q11EdgeS005G003082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082E0AtanShifted.lo) = q11EdgeS005G003082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G003082E0AtanValue_exact : atanI q11EdgeS005G003082E0AtanArgument = q11EdgeS005G003082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082E0AtanArgument q11EdgeS005G003082E0AtanMagnitude q11EdgeS005G003082E0AtanPositive q11EdgeS005G003082E0AtanValue
    q11EdgeS005G003082E0AtanMagnitude_exact q11EdgeS005G003082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E0AtanArgument = N3.frac (11550944818861006287649) (9163955391050000000000) := by simp only [q11EdgeS005G003082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (11550944818861006287649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082E0AtanPositive.lo = N3.frac (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_988d01b92a0ddb76
  have hBridge10 : q11EdgeS005G003082E0AtanPositive.hi = N3.frac (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9df3c8fd22a9dbd7
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (989695406910 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1007424546939547143872201697895308600856027570489862400160115291067638882177276391243738718067067335924389759340590469907079600235385205039572166896948472015890961025441202176 rfl
  have hInt13 : (1474699870099728459782787918111636596561894573829863667612858272847692184742433384537569961812542887657576386650312046433300512846774762815482142339988179032159243935908208151 : Int) * 1099511627776 < ((989695406910 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 630907452312471862069399745366904774828401773554691526976272038664476082923263223475337963142047694729629026065253345633033636665830434183618761161534215984109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS005G003082E0AtanPositive.lo) = N3.frac (989695406910) 1099511627776 := root129_rdn_cert (989695406910 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((989695406912 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1007424558971679072477314482949804562254478848509863413195263400409011892125063434177985740107724864025357700297256911736965231240259493747916892034554944886401430671016853503 rfl
  have hInt17 : (1474699870101218514066795838666492691665060208236589544211928811552684703574614222731904032477945760079313081536110931664172723821778088679632834997784510048808089516466135529 : Int) * 1099511627776 ≤ (989695406912 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 630907440280339933464286960312408813429950495534690513941123929323103072975476180541090941101390166628661085108586903803148005660956145475274036023927743113598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS005G003082E0AtanPositive.hi) = N3.frac (989695406912) 1099511627776 := root129_rup_cert (989695406912 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082E0AtanValue.lo = N3.frac (494847703455) (549755813888) := by simp only [q11EdgeS005G003082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082E0AtanValue.hi = N3.frac (15463990733) (17179869184) := by simp only [q11EdgeS005G003082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (989695406910 : Int) * 549755813888 = (494847703455 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082E0AtanPositive.lo) = q11EdgeS005G003082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (989695406912 : Int) * 17179869184 = (15463990733 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082E0AtanPositive.hi) = q11EdgeS005G003082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082E0 : EV := ⟨⟨((465292963231 : Rat) / 1099511627776), ((465292963237 : Rat) / 1099511627776)⟩, ⟨((161189455783 : Rat) / 274877906944), ((1289515646267 : Rat) / 2199023255552)⟩, ⟨((494847703455 : Rat) / 549755813888), ((15463990733 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G003082E0AtU_exact : edge q11EdgeS005G003082E0U q11EdgeS005G003082Y = q11EdgeS005G003082E0 := by
  refine q11Edge082_exact q11EdgeS005G003082E0U q11EdgeS005G003082Y q11EdgeS005G003082E0LogArgument q11EdgeS005G003082E0AtanArgument q11EdgeS005G003082E0LogValue q11EdgeS005G003082E0AtanValue q11EdgeS005G003082E0
    q11EdgeS005G003082E0LogArgument_exact q11EdgeS005G003082E0AtanArgument_exact q11EdgeS005G003082E0LogValue_exact q11EdgeS005G003082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E0U = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (11550944818861006287649 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082E0LogValue.lo = N3.frac (161189455783) (137438953472) := by simp only [q11EdgeS005G003082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082E0LogValue.hi = N3.frac (1289515646267) (1099511627776) := by simp only [q11EdgeS005G003082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (161189455783 : Int) * (274877906944 : Int) = (161189455783 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.lo) = N3.frac (161189455783) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1289515646267 : Int) * (2199023255552 : Int) = (1289515646267 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.hi) = N3.frac (1289515646267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082E0AtanValue.lo = N3.frac (494847703455) (549755813888) := by simp only [q11EdgeS005G003082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082E0AtanValue.hi = N3.frac (15463990733) (17179869184) := by simp only [q11EdgeS005G003082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((161189455783 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-113688451161 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.lo) - (1 : Rat)) = N3.frac (-113688451161) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11550944818861006287649 : Int) * (-113688451161 : Int) * (2254758651338198252952192286720000 : Int) = (-1313209025902485504980697254010489 : Int) * 8202764188675058005000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1313209025902485504980697254010489) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (494847703455 : Int) * (7046120785431869540475600896 : Int) = (7085566062226810876683984375 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.lo) = N3.frac (7085566062226810876683984375) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1313209025902485504980697254010489 : Int) * 7046120785431869540475600896 + (7085566062226810876683984375 : Int) * 2254758651338198252952192286720000) * (2254758651338198252952192286720000 : Int) = (954172114010093975558177745989511 : Int) * 2254758651338198252952192286720000 * 7046120785431869540475600896 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.lo)) = N3.frac (954172114010093975558177745989511) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1289515646267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-909507609285 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.hi) - (1 : Rat)) = N3.frac (-909507609285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11550944818861006287649 : Int) * (-909507609285 : Int) * (3607613842141117204723507658752000 : Int) = (-2101134441437046241077799002644193 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2101134441437046241077799002644193) (3607613842141117204723507658752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (220191274544745923139862528 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (15463990733 : Int) * (220191274544745923139862528 : Int) = (221423939445035298655703125 : Int) * 1640552837735011601 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.hi) = N3.frac (221423939445035298655703125) (220191274544745923139862528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (220191274544745923139862528 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2101134441437046241077799002644193 : Int) * 220191274544745923139862528 + (221423939445035298655703125 : Int) * 3607613842141117204723507658752000) * (3607613842141117204723507658752000 : Int) = (1526675382430412092097240997355807 : Int) * 3607613842141117204723507658752000 * 220191274544745923139862528 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.hi)) = N3.frac (1526675382430412092097240997355807) (3607613842141117204723507658752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2254758651338198252952192286720000 : Nat) := by decide +kernel
  have hInt79 : (465292963231 : Int) * 2254758651338198252952192286720000 ≤ (954172114010093975558177745989511 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (954172114010093975558177745989511 : Int) * 1099511627776 < ((465292963231 : Int)+1) * 2254758651338198252952192286720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.lo))) = N3.frac (465292963231) 1099511627776 := root129_rdn_cert (465292963231 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3607613842141117204723507658752000 : Nat) := by decide +kernel
  have hInt83 : ((465292963237 : Int)-1) * 3607613842141117204723507658752000 < (1526675382430412092097240997355807 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1526675382430412092097240997355807 : Int) * 1099511627776 ≤ (465292963237 : Int) * 3607613842141117204723507658752000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.hi))) = N3.frac (465292963237) 1099511627776 := root129_rup_cert (465292963237 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082E0.g.lo = N3.frac (465292963231) (1099511627776) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (465292963231 : Int) * 1099511627776 = (465292963231 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.lo))) = q11EdgeS005G003082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082E0.g.hi = N3.frac (465292963237) (1099511627776) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (465292963237 : Int) * 1099511627776 = (465292963237 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E0AtanValue.hi))) = q11EdgeS005G003082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082E0.l.lo = N3.frac (161189455783) (274877906944) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (161189455783 : Int) * 274877906944 = (161189455783 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.lo) = q11EdgeS005G003082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082E0.l.hi = N3.frac (1289515646267) (2199023255552) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1289515646267 : Int) * 2199023255552 = (1289515646267 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E0LogValue.hi) = q11EdgeS005G003082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082E0.a.lo = N3.frac (494847703455) (549755813888) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (494847703455 : Int) * 549755813888 = (494847703455 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082E0AtanValue.lo = q11EdgeS005G003082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082E0.a.hi = N3.frac (15463990733) (17179869184) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (15463990733 : Int) * 17179869184 = (15463990733 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082E0AtanValue.hi = q11EdgeS005G003082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082E0_exact : edge (q11EdgeS005G003082X) q11EdgeS005G003082Y = q11EdgeS005G003082E0 := by
  rw [q11EdgeS005G003082E0U_exact]
  exact q11EdgeS005G003082E0AtU_exact

end Li2Lean.P0.Q11Data
end
