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

def q11EdgeS005G003082P05U : Rat := ((2186763076885165266637 : Rat) / 4101382094337529002500)
def q11EdgeS005G003082P05LogArgument : Rat := ((25776452356716864824288115140084551305289769 : Rat) / 16821335083752495650232288297528645006250000)
def q11EdgeS005G003082P05AtanArgument : Rat := ((2186763076885165266637 : Rat) / 4581977695525000000000)
theorem q11EdgeS005G003082P05U_exact : q11EdgeS005G003082X - pinnedEdge 5 = q11EdgeS005G003082P05U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (28 : Int) * 8202764188675058005000) * (4101382094337529002500 : Int) = (2186763076885165266637 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 5) = N3.frac (2186763076885165266637) (4101382094337529002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P05U = N3.frac (2186763076885165266637) (4101382094337529002500) := by simp only [q11EdgeS005G003082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2186763076885165266637 : Int) * 4101382094337529002500 = (2186763076885165266637 : Int) * 4101382094337529002500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 5) = q11EdgeS005G003082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P05LogArgument_exact : q11EdgeS005G003082P05U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P05LogArgument := by
  have hBridge1 : q11EdgeS005G003082P05U = N3.frac (2186763076885165266637) (4101382094337529002500) := by simp only [q11EdgeS005G003082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2186763076885165266637 : Int) * (2186763076885165266637 : Int) * (16821335083752495650232288297528645006250000 : Int) = (4781932754428275219262490140084551305289769 : Int) * 4101382094337529002500 * 4101382094337529002500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05U * q11EdgeS005G003082P05U) = N3.frac (4781932754428275219262490140084551305289769) (16821335083752495650232288297528645006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05U ^ 2) = (q11EdgeS005G003082P05U * q11EdgeS005G003082P05U) := pow_two q11EdgeS005G003082P05U
  have hBridge8 : (q11EdgeS005G003082P05U ^ 2) = N3.frac (4781932754428275219262490140084551305289769) (16821335083752495650232288297528645006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4781932754428275219262490140084551305289769 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 16821335083752495650232288297528645006250000) * (16821335083752495650232288297528645006250000 : Int) = (25776452356716864824288115140084551305289769 : Int) * 16821335083752495650232288297528645006250000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P05U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (25776452356716864824288115140084551305289769) (16821335083752495650232288297528645006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P05LogArgument = N3.frac (25776452356716864824288115140084551305289769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25776452356716864824288115140084551305289769 : Int) * 16821335083752495650232288297528645006250000 = (25776452356716864824288115140084551305289769 : Int) * 16821335083752495650232288297528645006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P05U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P05AtanArgument_exact : q11EdgeS005G003082P05U / q11EdgeS005G003082Y = q11EdgeS005G003082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P05U = N3.frac (2186763076885165266637) (4101382094337529002500) := by simp only [q11EdgeS005G003082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2186763076885165266637 : Int) * 1640552837735011601 * (4581977695525000000000 : Int) = (2186763076885165266637 : Int) * 4101382094337529002500 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P05U / q11EdgeS005G003082Y) = N3.frac (2186763076885165266637) (4581977695525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P05AtanArgument = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2186763076885165266637 : Int) * 4581977695525000000000 = (2186763076885165266637 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P05U / q11EdgeS005G003082Y) = q11EdgeS005G003082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P05LogK : Int := 1
def q11EdgeS005G003082P05LogDown : Rat := ((421213728695 : Rat) / 549755813888)
def q11EdgeS005G003082P05LogUp : Rat := ((842427457391 : Rat) / 1099511627776)
def q11EdgeS005G003082P05LogY : Rat := ((-128542085193 : Rat) / 970969542583)
theorem q11EdgeS005G003082P05LogK_exact : logRed q11EdgeS005G003082P05LogArgument = q11EdgeS005G003082P05LogK := by
  have hBridge1 : q11EdgeS005G003082P05LogArgument = N3.frac (25776452356716864824288115140084551305289769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16821335083752495650232288297528645006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-460552793504095597961782768861205639635671 : Int) * 25776452356716864824288115140084551305289769 + (705735726706831068276955800207829825445959 : Int) * 16821335083752495650232288297528645006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P05LogArgument.num = (25776452356716864824288115140084551305289769 : Int) ∧ q11EdgeS005G003082P05LogArgument.den = (16821335083752495650232288297528645006250000 : Nat) := N3.canonical hInt2 (-460552793504095597961782768861205639635671) (705735726706831068276955800207829825445959) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25776452356716864824288115140084551305289769 := by decide +kernel
  have hInt6 : (25776452356716864824288115140084551305289769 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 25776452356716864824288115140084551305289769 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 16821335083752495650232288297528645006250000 := by decide +kernel
  have hInt9 : (16821335083752495650232288297528645006250000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 16821335083752495650232288297528645006250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33642670167504991300464576595057290012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25776452356716864824288115140084551305289769 : Int) * 1 * (33642670167504991300464576595057290012500000 : Int) = (25776452356716864824288115140084551305289769 : Int) * 16821335083752495650232288297528645006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P05LogArgument / pow2z (1 : Int)) = N3.frac (25776452356716864824288115140084551305289769) (33642670167504991300464576595057290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33642670167504991300464576595057290012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (25776452356716864824288115140084551305289769 : Int) * 3 ≤ (4 : Int) * 33642670167504991300464576595057290012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (33642670167504991300464576595057290012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 33642670167504991300464576595057290012500000 ≤ (25776452356716864824288115140084551305289769 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25776452356716864824288115140084551305289769 : Int) - (Nat.log2 16821335083752495650232288297528645006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082P05LogDown_exact : rdn (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK) = q11EdgeS005G003082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogArgument = N3.frac (25776452356716864824288115140084551305289769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33642670167504991300464576595057290012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25776452356716864824288115140084551305289769 : Int) * 1 * (33642670167504991300464576595057290012500000 : Int) = (25776452356716864824288115140084551305289769 : Int) * 16821335083752495650232288297528645006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK) = N3.frac (25776452356716864824288115140084551305289769) (33642670167504991300464576595057290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33642670167504991300464576595057290012500000 : Nat) := by decide +kernel
  have hInt17 : (842427457390 : Int) * 33642670167504991300464576595057290012500000 ≤ (25776452356716864824288115140084551305289769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (25776452356716864824288115140084551305289769 : Int) * 1099511627776 < ((842427457390 : Int)+1) * 33642670167504991300464576595057290012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK)) = N3.frac (842427457390) 1099511627776 := root129_rdn_cert (842427457390 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P05LogDown = N3.frac (421213728695) (549755813888) := by simp only [q11EdgeS005G003082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (842427457390 : Int) * 549755813888 = (421213728695 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK)) = q11EdgeS005G003082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P05LogUp_exact : rup (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK) = q11EdgeS005G003082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogArgument = N3.frac (25776452356716864824288115140084551305289769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33642670167504991300464576595057290012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25776452356716864824288115140084551305289769 : Int) * 1 * (33642670167504991300464576595057290012500000 : Int) = (25776452356716864824288115140084551305289769 : Int) * 16821335083752495650232288297528645006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK) = N3.frac (25776452356716864824288115140084551305289769) (33642670167504991300464576595057290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33642670167504991300464576595057290012500000 : Nat) := by decide +kernel
  have hInt17 : ((842427457391 : Int)-1) * 33642670167504991300464576595057290012500000 < (25776452356716864824288115140084551305289769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (25776452356716864824288115140084551305289769 : Int) * 1099511627776 ≤ (842427457391 : Int) * 33642670167504991300464576595057290012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK)) = N3.frac (842427457391) 1099511627776 := root129_rup_cert (842427457391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P05LogUp = N3.frac (842427457391) (1099511627776) := by simp only [q11EdgeS005G003082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (842427457391 : Int) * 1099511627776 = (842427457391 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P05LogArgument / pow2z q11EdgeS005G003082P05LogK)) = q11EdgeS005G003082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P05LogY_exact : logCoordinate q11EdgeS005G003082P05LogDown = q11EdgeS005G003082P05LogY := by
  have hBridge1 : q11EdgeS005G003082P05LogDown = N3.frac (421213728695) (549755813888) := by simp only [q11EdgeS005G003082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((421213728695 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128542085193 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P05LogDown - (1 : Rat)) = N3.frac (-128542085193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((421213728695 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (970969542583 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P05LogDown + (1 : Rat)) = N3.frac (970969542583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-128542085193 : Int) * 549755813888 * (970969542583 : Int) = (-128542085193 : Int) * 549755813888 * (970969542583 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P05LogDown - (1 : Rat)) / (q11EdgeS005G003082P05LogDown + (1 : Rat))) = N3.frac (-128542085193) (970969542583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P05LogDown = ((q11EdgeS005G003082P05LogDown - (1 : Rat)) / (q11EdgeS005G003082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P05LogDown = N3.frac (-128542085193) (970969542583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-128542085193 : Int) * 970969542583 = (-128542085193 : Int) * 970969542583 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P05LogDown = q11EdgeS005G003082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P05LogH0 : Rat := ((288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828 : Rat) / 286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865)
def q11EdgeS005G003082P05LogH1 : Rat := ((307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361 : Rat) / 912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355)
def q11EdgeS005G003082P05LogH2 : Rat := ((65343374738936515042674032394123507902780954584755732032604101157897907808 : Rat) / 322622292149291127623040184123031372987948816278044638641632962620699022065)
def q11EdgeS005G003082P05LogH3 : Rat := ((9912400356201057319038895216243048857161914034071 : Rat) / 68440496866036713685309291170926336914256655620717)
def q11EdgeS005G003082P05LogH4 : Rat := ((10519307987854122982056020 : Rat) / 93335403409760184780877011)
def q11EdgeS005G003082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P05LogP1 : Rat := ((16523067665764469847249 : Rat) / 942781852623840250311889)
def q11EdgeS005G003082P05LogP2 : Rat := ((273011765087431326253479296354522909392868001 : Rat) / 888837621636840437471549235986056323561774748321)
def q11EdgeS005G003082P05LogP3 : Rat := ((4510991868089421707080497852453144661829948180030124533054489979249 : Rat) / 837979979608548383436468010709172397371295626696219840627618084729088369)
def q11EdgeS005G003082P05LogP4 : Rat := ((74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001 : Rat) / 790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041)
def q11EdgeS005G003082P05LogP5 : Rat := ((1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249 : Rat) / 744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449)
def q11EdgeS005G003082P05LogP6 : Rat := ((20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001 : Rat) / 702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161)
theorem q11EdgeS005G003082P05LogH6_exact : hsum (q11EdgeS005G003082P05LogY ^ 2) 6 0 = q11EdgeS005G003082P05LogH6 := by
  have hBridge1 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge8 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P05LogH5_exact : hsum (q11EdgeS005G003082P05LogY ^ 2) 5 1 = q11EdgeS005G003082P05LogH5 := by
  have hBridge1 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge8 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16523067665764469847249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 942781852623840250311889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH6)) = q11EdgeS005G003082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 5 0 q11EdgeS005G003082P05LogH6 q11EdgeS005G003082P05LogH5 q11EdgeS005G003082P05LogH6_exact hBridge32
theorem q11EdgeS005G003082P05LogH4_exact : hsum (q11EdgeS005G003082P05LogY ^ 2) 4 2 = q11EdgeS005G003082P05LogH4 := by
  have hBridge1 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge8 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogH4 = N3.frac (10519307987854122982056020) (93335403409760184780877011) := by simp only [q11EdgeS005G003082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10370600378862242753430779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16523067665764469847249 : Int) * (1 : Int) * (10370600378862242753430779 : Int) = (16523067665764469847249 : Int) * 942781852623840250311889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH5) = N3.frac (16523067665764469847249) (10370600378862242753430779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10370600378862242753430779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (93335403409760184780877011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10370600378862242753430779 + (16523067665764469847249 : Int) * 9) * (93335403409760184780877011 : Int) = (10519307987854122982056020 : Int) * 9 * 10370600378862242753430779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH5)) = N3.frac (10519307987854122982056020) (93335403409760184780877011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93335403409760184780877011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93335403409760184780877011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10519307987854122982056020 : Int) * 93335403409760184780877011 = (10519307987854122982056020 : Int) * 93335403409760184780877011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH5)) = q11EdgeS005G003082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 4 1 q11EdgeS005G003082P05LogH5 q11EdgeS005G003082P05LogH4 q11EdgeS005G003082P05LogH5_exact hBridge32
theorem q11EdgeS005G003082P05LogH3_exact : hsum (q11EdgeS005G003082P05LogY ^ 2) 3 3 = q11EdgeS005G003082P05LogH3 := by
  have hBridge1 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge8 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogH3 = N3.frac (9912400356201057319038895216243048857161914034071) (68440496866036713685309291170926336914256655620717) := by simp only [q11EdgeS005G003082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P05LogH4 = N3.frac (10519307987854122982056020) (93335403409760184780877011) := by simp only [q11EdgeS005G003082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93335403409760184780877011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9777213838005244812187041595846619559179522231531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16523067665764469847249 : Int) * (10519307987854122982056020 : Int) * (9777213838005244812187041595846619559179522231531 : Int) = (19312359742258929550264802913775613997484543220 : Int) * 942781852623840250311889 * 93335403409760184780877011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH4) = N3.frac (19312359742258929550264802913775613997484543220) (9777213838005244812187041595846619559179522231531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9777213838005244812187041595846619559179522231531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68440496866036713685309291170926336914256655620717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9777213838005244812187041595846619559179522231531 + (19312359742258929550264802913775613997484543220 : Int) * 7) * (68440496866036713685309291170926336914256655620717 : Int) = (9912400356201057319038895216243048857161914034071 : Int) * 7 * 9777213838005244812187041595846619559179522231531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH4)) = N3.frac (9912400356201057319038895216243048857161914034071) (68440496866036713685309291170926336914256655620717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68440496866036713685309291170926336914256655620717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68440496866036713685309291170926336914256655620717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9912400356201057319038895216243048857161914034071 : Int) * 68440496866036713685309291170926336914256655620717 = (9912400356201057319038895216243048857161914034071 : Int) * 68440496866036713685309291170926336914256655620717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH4)) = q11EdgeS005G003082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 3 2 q11EdgeS005G003082P05LogH4 q11EdgeS005G003082P05LogH3 q11EdgeS005G003082P05LogH4_exact hBridge32
theorem q11EdgeS005G003082P05LogH2_exact : hsum (q11EdgeS005G003082P05LogY ^ 2) 2 4 = q11EdgeS005G003082P05LogH2 := by
  have hBridge1 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge8 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogH2 = N3.frac (65343374738936515042674032394123507902780954584755732032604101157897907808) (322622292149291127623040184123031372987948816278044638641632962620699022065) := by simp only [q11EdgeS005G003082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P05LogH3 = N3.frac (9912400356201057319038895216243048857161914034071) (68440496866036713685309291170926336914256655620717) := by simp only [q11EdgeS005G003082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68440496866036713685309291170926336914256655620717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64524458429858225524608036824606274597589763255608927728326592524139804413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16523067665764469847249 : Int) * (9912400356201057319038895216243048857161914034071 : Int) * (64524458429858225524608036824606274597589763255608927728326592524139804413 : Int) = (163783261815657903613199113903446661038238265829360860855501726751620679 : Int) * 942781852623840250311889 * 68440496866036713685309291170926336914256655620717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH3) = N3.frac (163783261815657903613199113903446661038238265829360860855501726751620679) (64524458429858225524608036824606274597589763255608927728326592524139804413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64524458429858225524608036824606274597589763255608927728326592524139804413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (322622292149291127623040184123031372987948816278044638641632962620699022065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 64524458429858225524608036824606274597589763255608927728326592524139804413 + (163783261815657903613199113903446661038238265829360860855501726751620679 : Int) * 5) * (322622292149291127623040184123031372987948816278044638641632962620699022065 : Int) = (65343374738936515042674032394123507902780954584755732032604101157897907808 : Int) * 5 * 64524458429858225524608036824606274597589763255608927728326592524139804413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH3)) = N3.frac (65343374738936515042674032394123507902780954584755732032604101157897907808) (322622292149291127623040184123031372987948816278044638641632962620699022065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (322622292149291127623040184123031372987948816278044638641632962620699022065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (322622292149291127623040184123031372987948816278044638641632962620699022065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65343374738936515042674032394123507902780954584755732032604101157897907808 : Int) * 322622292149291127623040184123031372987948816278044638641632962620699022065 = (65343374738936515042674032394123507902780954584755732032604101157897907808 : Int) * 322622292149291127623040184123031372987948816278044638641632962620699022065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH3)) = q11EdgeS005G003082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 2 3 q11EdgeS005G003082P05LogH3 q11EdgeS005G003082P05LogH2 q11EdgeS005G003082P05LogH3_exact hBridge32
theorem q11EdgeS005G003082P05LogH1_exact : hsum (q11EdgeS005G003082P05LogY ^ 2) 1 5 = q11EdgeS005G003082P05LogH1 := by
  have hBridge1 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge8 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogH1 = N3.frac (307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361) (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355) := by simp only [q11EdgeS005G003082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P05LogH2 = N3.frac (65343374738936515042674032394123507902780954584755732032604101157897907808) (322622292149291127623040184123031372987948816278044638641632962620699022065) := by simp only [q11EdgeS005G003082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (322622292149291127623040184123031372987948816278044638641632962620699022065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (304162442290258521278227341113222068406261461160416039781167294045288429667867360558592313542830785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16523067665764469847249 : Int) * (65343374738936515042674032394123507902780954584755732032604101157897907808 : Int) * (304162442290258521278227341113222068406261461160416039781167294045288429667867360558592313542830785 : Int) = (1079673002320852787894802362693886077705646430128889938565040170279394013373384985931918444420192 : Int) * 942781852623840250311889 * 322622292149291127623040184123031372987948816278044638641632962620699022065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH2) = N3.frac (1079673002320852787894802362693886077705646430128889938565040170279394013373384985931918444420192) (304162442290258521278227341113222068406261461160416039781167294045288429667867360558592313542830785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (304162442290258521278227341113222068406261461160416039781167294045288429667867360558592313542830785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 304162442290258521278227341113222068406261461160416039781167294045288429667867360558592313542830785 + (1079673002320852787894802362693886077705646430128889938565040170279394013373384985931918444420192 : Int) * 3) * (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 : Int) = (307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361 : Int) * 3 * 304162442290258521278227341113222068406261461160416039781167294045288429667867360558592313542830785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH2)) = N3.frac (307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361) (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361 : Int) * 912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 = (307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361 : Int) * 912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH2)) = q11EdgeS005G003082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 1 4 q11EdgeS005G003082P05LogH2 q11EdgeS005G003082P05LogH1 q11EdgeS005G003082P05LogH2_exact hBridge32
theorem q11EdgeS005G003082P05LogH0_exact : hsum (q11EdgeS005G003082P05LogY ^ 2) 0 6 = q11EdgeS005G003082P05LogH0 := by
  have hBridge1 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge8 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P05LogH0 = N3.frac (288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828) (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865) := by simp only [q11EdgeS005G003082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P05LogH1 = N3.frac (307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361) (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355) := by simp only [q11EdgeS005G003082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16523067665764469847249 : Int) * (307401461297221079641911748201303726639378400450802709596862414556126611707987515516388068876091361 : Int) * (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) = (1693071715189620574516555923210206218081633858198246577378412549183703220661216788280675543139450087631617906283946171963 : Int) * 942781852623840250311889 * 912487326870775563834682023339666205218784383481248119343501882135865289003602081675776940628492355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH1) = N3.frac (1693071715189620574516555923210206218081633858198246577378412549183703220661216788280675543139450087631617906283946171963) (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 + (1693071715189620574516555923210206218081633858198246577378412549183703220661216788280675543139450087631617906283946171963 : Int) * 1) * (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) = (288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828 : Int) * 1 * 286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH1)) = N3.frac (288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828) (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828 : Int) * 286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 = (288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828 : Int) * 286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P05LogY ^ 2) * q11EdgeS005G003082P05LogH1)) = q11EdgeS005G003082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 0 5 q11EdgeS005G003082P05LogH1 q11EdgeS005G003082P05LogH0 q11EdgeS005G003082P05LogH1_exact hBridge32
theorem q11EdgeS005G003082P05LogP0_exact : (q11EdgeS005G003082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P05LogP0 := by
  have hBridge1 : q11EdgeS005G003082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P05LogP1_exact : (q11EdgeS005G003082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P05LogP1 := by
  have hBridge1 : q11EdgeS005G003082P05LogP1 = N3.frac (16523067665764469847249) (942781852623840250311889) := by simp only [q11EdgeS005G003082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge10 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16523067665764469847249 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 1 * 942781852623840250311889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogP0 * (q11EdgeS005G003082P05LogY ^ 2)) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16523067665764469847249 : Int) * 942781852623840250311889 = (16523067665764469847249 : Int) * 942781852623840250311889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P05LogP0 * (q11EdgeS005G003082P05LogY ^ 2)) = q11EdgeS005G003082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 0 q11EdgeS005G003082P05LogP0 q11EdgeS005G003082P05LogP1 q11EdgeS005G003082P05LogP0_exact hBridge19
theorem q11EdgeS005G003082P05LogP2_exact : (q11EdgeS005G003082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P05LogP2 := by
  have hBridge1 : q11EdgeS005G003082P05LogP2 = N3.frac (273011765087431326253479296354522909392868001) (888837621636840437471549235986056323561774748321) := by simp only [q11EdgeS005G003082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P05LogP1 = N3.frac (16523067665764469847249) (942781852623840250311889) := by simp only [q11EdgeS005G003082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge10 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge9.trans hBridge8
  have hInt11 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (888837621636840437471549235986056323561774748321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16523067665764469847249 : Int) * (16523067665764469847249 : Int) * (888837621636840437471549235986056323561774748321 : Int) = (273011765087431326253479296354522909392868001 : Int) * 942781852623840250311889 * 942781852623840250311889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogP1 * (q11EdgeS005G003082P05LogY ^ 2)) = N3.frac (273011765087431326253479296354522909392868001) (888837621636840437471549235986056323561774748321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888837621636840437471549235986056323561774748321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (888837621636840437471549235986056323561774748321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (273011765087431326253479296354522909392868001 : Int) * 888837621636840437471549235986056323561774748321 = (273011765087431326253479296354522909392868001 : Int) * 888837621636840437471549235986056323561774748321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P05LogP1 * (q11EdgeS005G003082P05LogY ^ 2)) = q11EdgeS005G003082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 1 q11EdgeS005G003082P05LogP1 q11EdgeS005G003082P05LogP2 q11EdgeS005G003082P05LogP1_exact hBridge19
theorem q11EdgeS005G003082P05LogP3_exact : (q11EdgeS005G003082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P05LogP3 := by
  have hBridge1 : q11EdgeS005G003082P05LogP3 = N3.frac (4510991868089421707080497852453144661829948180030124533054489979249) (837979979608548383436468010709172397371295626696219840627618084729088369) := by simp only [q11EdgeS005G003082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P05LogP2 = N3.frac (273011765087431326253479296354522909392868001) (888837621636840437471549235986056323561774748321) := by simp only [q11EdgeS005G003082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge10 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge9.trans hBridge8
  have hInt11 : (888837621636840437471549235986056323561774748321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (837979979608548383436468010709172397371295626696219840627618084729088369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (273011765087431326253479296354522909392868001 : Int) * (16523067665764469847249 : Int) * (837979979608548383436468010709172397371295626696219840627618084729088369 : Int) = (4510991868089421707080497852453144661829948180030124533054489979249 : Int) * 888837621636840437471549235986056323561774748321 * 942781852623840250311889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogP2 * (q11EdgeS005G003082P05LogY ^ 2)) = N3.frac (4510991868089421707080497852453144661829948180030124533054489979249) (837979979608548383436468010709172397371295626696219840627618084729088369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837979979608548383436468010709172397371295626696219840627618084729088369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (837979979608548383436468010709172397371295626696219840627618084729088369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4510991868089421707080497852453144661829948180030124533054489979249 : Int) * 837979979608548383436468010709172397371295626696219840627618084729088369 = (4510991868089421707080497852453144661829948180030124533054489979249 : Int) * 837979979608548383436468010709172397371295626696219840627618084729088369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P05LogP2 * (q11EdgeS005G003082P05LogY ^ 2)) = q11EdgeS005G003082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 2 q11EdgeS005G003082P05LogP2 q11EdgeS005G003082P05LogP3 q11EdgeS005G003082P05LogP2_exact hBridge19
theorem q11EdgeS005G003082P05LogP4_exact : (q11EdgeS005G003082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P05LogP4 := by
  have hBridge1 : q11EdgeS005G003082P05LogP4 = N3.frac (74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001) (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041) := by simp only [q11EdgeS005G003082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P05LogP3 = N3.frac (4510991868089421707080497852453144661829948180030124533054489979249) (837979979608548383436468010709172397371295626696219840627618084729088369) := by simp only [q11EdgeS005G003082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge10 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge9.trans hBridge8
  have hInt11 : (837979979608548383436468010709172397371295626696219840627618084729088369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4510991868089421707080497852453144661829948180030124533054489979249 : Int) * (16523067665764469847249 : Int) * (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 : Int) = (74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001 : Int) * 837979979608548383436468010709172397371295626696219840627618084729088369 * 942781852623840250311889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogP3 * (q11EdgeS005G003082P05LogY ^ 2)) = N3.frac (74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001) (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001 : Int) * 790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 = (74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001 : Int) * 790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P05LogP3 * (q11EdgeS005G003082P05LogY ^ 2)) = q11EdgeS005G003082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 3 q11EdgeS005G003082P05LogP3 q11EdgeS005G003082P05LogP4 q11EdgeS005G003082P05LogP3_exact hBridge19
theorem q11EdgeS005G003082P05LogP5_exact : (q11EdgeS005G003082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P05LogP5 := by
  have hBridge1 : q11EdgeS005G003082P05LogP5 = N3.frac (1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249) (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449) := by simp only [q11EdgeS005G003082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P05LogP4 = N3.frac (74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001) (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041) := by simp only [q11EdgeS005G003082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge10 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge9.trans hBridge8
  have hInt11 : (790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74535423876154786401150676987855068504461504541640189644037081913198286289415084209736001 : Int) * (16523067665764469847249 : Int) * (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 : Int) = (1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249 : Int) * 790032317637035120203187898995381995860419379637444259171863101416333583552902235217122892319041 * 942781852623840250311889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogP4 * (q11EdgeS005G003082P05LogY ^ 2)) = N3.frac (1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249) (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249 : Int) * 744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 = (1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249 : Int) * 744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P05LogP4 * (q11EdgeS005G003082P05LogY ^ 2)) = q11EdgeS005G003082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 4 q11EdgeS005G003082P05LogP4 q11EdgeS005G003082P05LogP5 q11EdgeS005G003082P05LogP4_exact hBridge19
theorem q11EdgeS005G003082P05LogP6_exact : (q11EdgeS005G003082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P05LogP6 := by
  have hBridge1 : q11EdgeS005G003082P05LogP6 = N3.frac (20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001) (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161) := by simp only [q11EdgeS005G003082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P05LogP5 = N3.frac (1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249) (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449) := by simp only [q11EdgeS005G003082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge10 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge9.trans hBridge8
  have hInt11 : (744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1231553852202142199825077986784455560587166297576981780823805363758019360615921604265858716740881017563086111249 : Int) * (16523067665764469847249 : Int) * (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 : Int) = (20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001 : Int) * 744828132054550193203373891880689213816048440004114473413595556942337521653996016977616026216281923508598858962743378449 * 942781852623840250311889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P05LogP5 * (q11EdgeS005G003082P05LogY ^ 2)) = N3.frac (20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001) (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001 : Int) * 702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 = (20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001 : Int) * 702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P05LogP5 * (q11EdgeS005G003082P05LogY ^ 2)) = q11EdgeS005G003082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05LogY ^ 2) 5 q11EdgeS005G003082P05LogP5 q11EdgeS005G003082P05LogP6 q11EdgeS005G003082P05LogP5_exact hBridge19
def q11EdgeS005G003082P05LogPositive : QI := ⟨((469286240811 : Rat) / 1099511627776), ((234643120415 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P05LogPositive_exact : logPos q11EdgeS005G003082P05LogArgument q11EdgeS005G003082P05LogK = q11EdgeS005G003082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P05LogArgument q11EdgeS005G003082P05LogK q11EdgeS005G003082P05LogDown q11EdgeS005G003082P05LogUp q11EdgeS005G003082P05LogY q11EdgeS005G003082P05LogH0 q11EdgeS005G003082P05LogP6 q11EdgeS005G003082P05LogPositive
    q11EdgeS005G003082P05LogDown_exact q11EdgeS005G003082P05LogUp_exact q11EdgeS005G003082P05LogY_exact q11EdgeS005G003082P05LogH0_exact q11EdgeS005G003082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P05LogDown = N3.frac (421213728695) (549755813888) := by simp only [q11EdgeS005G003082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P05LogUp = N3.frac (842427457391) (1099511627776) := by simp only [q11EdgeS005G003082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P05LogY = N3.frac (-128542085193) (970969542583) := by simp only [q11EdgeS005G003082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P05LogH0 = N3.frac (288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828) (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865) := by simp only [q11EdgeS005G003082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P05LogP6 = N3.frac (20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001) (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161) := by simp only [q11EdgeS005G003082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (421213728695 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (970969542583 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-128542085193 : Int) * 1 < (0 : Int) * 970969542583 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G003082P05LogY) = N3.frac (128542085193) (970969542583) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-128542085193) (970969542583))
  have hInt18 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-128542085193 : Int) * (288451902556191444957815504297275553537260283259782318841612701971983649057449683324662845636407990638442178606940146874828 : Int) * (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 : Int) = (-37078209032460895187385290844556651800582743830594250579173669010393641316345711345229682981796964235152580983297822420636073483221804 : Int) * 970969542583 * 286758830841001824383298948374065347319178649401584072264234289422799945836788466536382170093268540550810560700656200702865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0) = N3.frac (-37078209032460895187385290844556651800582743830594250579173669010393641316345711345229682981796964235152580983297822420636073483221804) (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-37078209032460895187385290844556651800582743830594250579173669010393641316345711345229682981796964235152580983297822420636073483221804 : Int) * (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 : Int) = (-74156418064921790374770581689113303601165487661188501158347338020787282632691422690459365963593928470305161966595644841272146966443608 : Int) * 1 * 278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) = N3.frac (-74156418064921790374770581689113303601165487661188501158347338020787282632691422690459365963593928470305161966595644841272146966443608) (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (681824955767843189666253433464170326747428902172280151130657778340277183236805210222892609255217997745963129727615426968244124455831711873012362227315995863 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128542085193 : Int) * (20349047633968890610933603909312389200843881048561695195282371608968523065651908684828974461410125364881641692999080789272556450604001 : Int) * (681824955767843189666253433464170326747428902172280151130657778340277183236805210222892609255217997745963129727615426968244124455831711873012362227315995863 : Int) = (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193 : Int) * 970969542583 * 702210446224743164515481957879626614800247344672873321897024687180467490514334447838978275762530214337462724210637143501091066968499841811080161 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) = N3.frac (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193) (681824955767843189666253433464170326747428902172280151130657778340277183236805210222892609255217997745963129727615426968244124455831711873012362227315995863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (970969542583 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-128542085193 : Int) * (-128542085193 : Int) * (942781852623840250311889 : Int) = (16523067665764469847249 : Int) * 970969542583 * 970969542583 := by decide +kernel
  have hBridge37 : (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) = N3.frac (16523067665764469847249) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G003082P05LogY ^ 2) = (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogY) := pow_two q11EdgeS005G003082P05LogY
  have hBridge39 : (q11EdgeS005G003082P05LogY ^ 2) = N3.frac (16523067665764469847249) (942781852623840250311889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 942781852623840250311889 - (16523067665764469847249 : Int) * 1) * (942781852623840250311889 : Int) = (926258784958075780464640 : Int) * 1 * 942781852623840250311889 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2)) = N3.frac (926258784958075780464640) (942781852623840250311889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (681824955767843189666253433464170326747428902172280151130657778340277183236805210222892609255217997745963129727615426968244124455831711873012362227315995863 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (942781852623840250311889 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (669875383500403833483873335478042600482661302971364688322274815104716082067593245648824456518052174641331094072577936815479349952761922938760875477963898880 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (926258784958075780464640 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193 : Int) * 942781852623840250311889 * (669875383500403833483873335478042600482661302971364688322274815104716082067593245648824456518052174641331094072577936815479349952761922938760875477963898880 : Int) = (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193 : Int) * 681824955767843189666253433464170326747428902172280151130657778340277183236805210222892609255217997745963129727615426968244124455831711873012362227315995863 * (926258784958075780464640 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))) = N3.frac (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193) (669875383500403833483873335478042600482661302971364688322274815104716082067593245648824456518052174641331094072577936815479349952761922938760875477963898880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (669875383500403833483873335478042600482661302971364688322274815104716082067593245648824456518052174641331094072577936815479349952761922938760875477963898880 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193 : Int) * (334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 : Int) = (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193 : Int) * 1 * 669875383500403833483873335478042600482661302971364688322274815104716082067593245648824456518052174641331094072577936815479349952761922938760875477963898880 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2)))) = N3.frac (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193) (334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G003082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G003082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G003082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((842427457391 : Int) * 549755813888 - (421213728695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G003082P05LogUp - q11EdgeS005G003082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (842427457390 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (421213728695 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (842427457390 : Int) = (1 : Int) * 1099511627776 * (421213728695 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P05LogUp - q11EdgeS005G003082P05LogDown) / q11EdgeS005G003082P05LogDown) = N3.frac (1) (842427457390) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-74156418064921790374770581689113303601165487661188501158347338020787282632691422690459365963593928470305161966595644841272146966443608 : Int) * 334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 - (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193 : Int) * 278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295) * (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) = (-6868803369567165466286275036389002303527527476951554441886494913329008344237437459743531016202602251628570310756341659557231391202486319331469564559606405973 : Int) * 278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 * 334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) = N3.frac (-6868803369567165466286275036389002303527527476951554441886494913329008344237437459743531016202602251628570310756341659557231391202486319331469564559606405973) (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G003082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6868803369567165466286275036389002303527527476951554441886494913329008344237437459743531016202602251628570310756341659557231391202486319331469564559606405973 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880) * (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 : Int) = (1049766790039614676794579908082352785135981948244917333897539690174811793428887158261484019132676401188387292515041283553539949420670205477844226689771478558591772904912571 : Int) * 25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) + ((q11EdgeS005G003082P05LogK : Rat) * L2.lo)) = N3.frac (1049766790039614676794579908082352785135981948244917333897539690174811793428887158261484019132676401188387292515041283553539949420670205477844226689771478558591772904912571) (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-74156418064921790374770581689113303601165487661188501158347338020787282632691422690459365963593928470305161966595644841272146966443608 : Int) * 334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 + (2615709014562044217622325130977350978705247345236975593908485383051116374760413178248342621853401625565426196863188594485362631770441192848657193 : Int) * 278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295) * (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) = (-6868803369164346278043720226875164233357015426230946350720000671867101595247565538030427386752357487863146460419266025240300347651740474038821620860913198251 : Int) * 278434090813323414622920275967311161866653918512715813322021985111600098500263672526560998023137857266004516993401907184403472147600295 * 334937691750201916741936667739021300241330651485682344161137407552358041033796622824412228259026087320665547036288968407739674976380961469380437738981949440 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) = N3.frac (-6868803369164346278043720226875164233357015426230946350720000671867101595247565538030427386752357487863146460419266025240300347651740474038821620860913198251) (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (842427457390 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6868803369164346278043720226875164233357015426230946350720000671867101595247565538030427386752357487863146460419266025240300347651740474038821620860913198251 : Int) * 842427457390 + (1 : Int) * 25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880) * (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) = (-6868803369133732126001871443339126069970266083375956503860164169381082381355794111898228702057869598509968918063886687689581949209729840972766192972146418859 : Int) * 25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 * 842427457390 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) + ((q11EdgeS005G003082P05LogUp - q11EdgeS005G003082P05LogDown) / q11EdgeS005G003082P05LogDown)) = N3.frac (-6868803369133732126001871443339126069970266083375956503860164169381082381355794111898228702057869598509968918063886687689581949209729840972766192972146418859) (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G003082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6868803369133732126001871443339126069970266083375956503860164169381082381355794111898228702057869598509968918063886687689581949209729840972766192972146418859 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880) * (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 : Int) = (1049766790080950101247380067089867908612619837820065208552778147293067742771810411151768927742480077133295542777149130823679709353622202178712769032972288146751552806979909 : Int) * 25790202264765547589129123415904640118582460164397540500407580381531569159602339957479741575945008723691247121794250567395954973181334033142293705901610106880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) + ((q11EdgeS005G003082P05LogUp - q11EdgeS005G003082P05LogDown) / q11EdgeS005G003082P05LogDown)) + ((q11EdgeS005G003082P05LogK : Rat) * L2.hi)) = N3.frac (1049766790080950101247380067089867908612619837820065208552778147293067742771810411151768927742480077133295542777149130823679709353622202178712769032972288146751552806979909) (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (469286240811 : Int) * 2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 ≤ (1049766790039614676794579908082352785135981948244917333897539690174811793428887158261484019132676401188387292515041283553539949420670205477844226689771478558591772904912571 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1049766790039614676794579908082352785135981948244917333897539690174811793428887158261484019132676401188387292515041283553539949420670205477844226689771478558591772904912571 : Int) * 1099511627776 < ((469286240811 : Int)+1) * 2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) + ((q11EdgeS005G003082P05LogK : Rat) * L2.lo))) = N3.frac (469286240811) 1099511627776 := root129_rdn_cert (469286240811 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((469286240830 : Int)-1) * 2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 < (1049766790080950101247380067089867908612619837820065208552778147293067742771810411151768927742480077133295542777149130823679709353622202178712769032972288146751552806979909 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1049766790080950101247380067089867908612619837820065208552778147293067742771810411151768927742480077133295542777149130823679709353622202178712769032972288146751552806979909 : Int) * 1099511627776 ≤ (469286240830 : Int) * 2459545351482920416748916951742614757402654663505319643059499776986271778068765636203741223902226326340794288806366974582286355322011378587941523161088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) + ((q11EdgeS005G003082P05LogUp - q11EdgeS005G003082P05LogDown) / q11EdgeS005G003082P05LogDown)) + ((q11EdgeS005G003082P05LogK : Rat) * L2.hi))) = N3.frac (469286240830) 1099511627776 := root129_rup_cert (469286240830 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G003082P05LogPositive.lo = N3.frac (469286240811) (1099511627776) := by simp only [q11EdgeS005G003082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G003082P05LogPositive.hi = N3.frac (234643120415) (549755813888) := by simp only [q11EdgeS005G003082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (469286240811 : Int) * 1099511627776 = (469286240811 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) + ((q11EdgeS005G003082P05LogK : Rat) * L2.lo))) = q11EdgeS005G003082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (469286240830 : Int) * 549755813888 = (234643120415 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G003082P05LogY * q11EdgeS005G003082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P05LogY) * q11EdgeS005G003082P05LogP6) / ((1 : Rat) - (q11EdgeS005G003082P05LogY ^ 2))))) + ((q11EdgeS005G003082P05LogUp - q11EdgeS005G003082P05LogDown) / q11EdgeS005G003082P05LogDown)) + ((q11EdgeS005G003082P05LogK : Rat) * L2.hi))) = q11EdgeS005G003082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G003082P05LogValue : QI := ⟨((469286240811 : Rat) / 1099511627776), ((234643120415 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P05LogValue_exact : logI q11EdgeS005G003082P05LogArgument = q11EdgeS005G003082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P05LogArgument q11EdgeS005G003082P05LogK q11EdgeS005G003082P05LogPositive q11EdgeS005G003082P05LogValue q11EdgeS005G003082P05LogK_exact q11EdgeS005G003082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P05LogArgument = N3.frac (25776452356716864824288115140084551305289769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16821335083752495650232288297528645006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 16821335083752495650232288297528645006250000 < (25776452356716864824288115140084551305289769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P05LogPositive.lo = N3.frac (469286240811) (1099511627776) := by simp only [q11EdgeS005G003082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P05LogPositive.hi = N3.frac (234643120415) (549755813888) := by simp only [q11EdgeS005G003082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P05LogValue.lo = N3.frac (469286240811) (1099511627776) := by simp only [q11EdgeS005G003082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P05LogValue.hi = N3.frac (234643120415) (549755813888) := by simp only [q11EdgeS005G003082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (469286240811 : Int) * 1099511627776 = (469286240811 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P05LogPositive.lo = q11EdgeS005G003082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (234643120415 : Int) * 549755813888 = (234643120415 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P05LogPositive.hi = q11EdgeS005G003082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P05AtanMagnitude : Rat := ((2186763076885165266637 : Rat) / 4581977695525000000000)
def q11EdgeS005G003082P05AtanReduced : Rat := ((2186763076885165266637 : Rat) / 4581977695525000000000)
def q11EdgeS005G003082P05AtanRatio : Rat := ((-208451541754669466726 : Rat) / 11350718467935165266637)
def q11EdgeS005G003082P05AtanDown : Rat := ((-20192104547 : Rat) / 1099511627776)
def q11EdgeS005G003082P05AtanUp : Rat := ((-10096052273 : Rat) / 549755813888)
def q11EdgeS005G003082P05AtanIndex : Nat := 2
theorem q11EdgeS005G003082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P05AtanArgument = q11EdgeS005G003082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P05AtanArgument = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4581977695525000000000 ≤ (2186763076885165266637 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P05AtanMagnitude = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2186763076885165266637 : Int) * 4581977695525000000000 = (2186763076885165266637 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P05AtanArgument = q11EdgeS005G003082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P05AtanMagnitude = q11EdgeS005G003082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P05AtanMagnitude = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2186763076885165266637 : Int) * 1 ≤ (1 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P05AtanReduced = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2186763076885165266637 : Int) * 4581977695525000000000 = (2186763076885165266637 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P05AtanMagnitude = q11EdgeS005G003082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P05AtanIndex_exact : atIdx q11EdgeS005G003082P05AtanReduced = q11EdgeS005G003082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P05AtanReduced = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4581977695525000000000 ≤ (2186763076885165266637 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4581977695525000000000 ≤ (2186763076885165266637 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2186763076885165266637 : Int) * 8 < (5 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G003082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G003082P05AtanIndex]
theorem q11EdgeS005G003082P05AtanRatio_exact : (q11EdgeS005G003082P05AtanReduced - (q11EdgeS005G003082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P05AtanReduced * ((q11EdgeS005G003082P05AtanIndex : Rat) / 4)) = q11EdgeS005G003082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P05AtanReduced = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G003082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G003082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2186763076885165266637 : Int) * 2 - (1 : Int) * 4581977695525000000000) * (4581977695525000000000 : Int) = (-104225770877334733363 : Int) * 4581977695525000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P05AtanReduced - ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-104225770877334733363) (4581977695525000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2186763076885165266637 : Int) * (1 : Int) * (9163955391050000000000 : Int) = (2186763076885165266637 : Int) * 4581977695525000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P05AtanReduced * ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2186763076885165266637) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9163955391050000000000 + (2186763076885165266637 : Int) * 1) * (9163955391050000000000 : Int) = (11350718467935165266637 : Int) * 1 * 9163955391050000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P05AtanReduced * ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11350718467935165266637) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11350718467935165266637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11350718467935165266637 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-104225770877334733363 : Int) * 9163955391050000000000 * (11350718467935165266637 : Int) = (-208451541754669466726 : Int) * 4581977695525000000000 * (11350718467935165266637 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P05AtanReduced - ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P05AtanReduced * ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-208451541754669466726) (11350718467935165266637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P05AtanRatio = N3.frac (-208451541754669466726) (11350718467935165266637) := by simp only [q11EdgeS005G003082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11350718467935165266637 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11350718467935165266637 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-208451541754669466726 : Int) * 11350718467935165266637 = (-208451541754669466726 : Int) * 11350718467935165266637 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P05AtanReduced - ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P05AtanReduced * ((q11EdgeS005G003082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P05AtanDown_exact : rdn q11EdgeS005G003082P05AtanRatio = q11EdgeS005G003082P05AtanDown := by
  have hBridge1 : q11EdgeS005G003082P05AtanRatio = N3.frac (-208451541754669466726) (11350718467935165266637) := by simp only [q11EdgeS005G003082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11350718467935165266637 : Nat) := by decide +kernel
  have hInt3 : (-20192104547 : Int) * 11350718467935165266637 ≤ (-208451541754669466726 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-208451541754669466726 : Int) * 1099511627776 < ((-20192104547 : Int)+1) * 11350718467935165266637 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P05AtanRatio) = N3.frac (-20192104547) 1099511627776 := root129_rdn_cert (-20192104547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-20192104547 : Int) * 1099511627776 = (-20192104547 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P05AtanRatio) = q11EdgeS005G003082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P05AtanUp_exact : rup q11EdgeS005G003082P05AtanRatio = q11EdgeS005G003082P05AtanUp := by
  have hBridge1 : q11EdgeS005G003082P05AtanRatio = N3.frac (-208451541754669466726) (11350718467935165266637) := by simp only [q11EdgeS005G003082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11350718467935165266637 : Nat) := by decide +kernel
  have hInt3 : ((-20192104546 : Int)-1) * 11350718467935165266637 < (-208451541754669466726 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-208451541754669466726 : Int) * 1099511627776 ≤ (-20192104546 : Int) * 11350718467935165266637 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P05AtanRatio) = N3.frac (-20192104546) 1099511627776 := root129_rup_cert (-20192104546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P05AtanUp = N3.frac (-10096052273) (549755813888) := by simp only [q11EdgeS005G003082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-20192104546 : Int) * 549755813888 = (-10096052273 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P05AtanRatio) = q11EdgeS005G003082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P05AtanH0 : Rat := ((8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G003082P05AtanH1 : Rat := ((2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G003082P05AtanH2 : Rat := ((1224130130150353033247821296540875450143748248261177885592672568656704743613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G003082P05AtanH3 : Rat := ((144650718918453301474753281397686867451773757666159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G003082P05AtanH4 : Rat := ((13294514525986588119091055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P05AtanP1 : Rat := ((407721086036978075209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082P05AtanP2 : Rat := ((166236483999172877966173691994162460393681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082P05AtanP3 : Rat := ((67778119795111494113914948739715573752660945506968019766354329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082P05AtanP4 : Rat := ((27634568612407260282516255111675872849474598343382304393241167349159342985504729761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082P05AtanP5 : Rat := ((11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082P05AtanP6 : Rat := ((4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082P05AtanH6_exact : hsum (-q11EdgeS005G003082P05AtanDown ^ 2) 6 0 = q11EdgeS005G003082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge8 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (-407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P05AtanH5_exact : hsum (-q11EdgeS005G003082P05AtanDown ^ 2) 5 1 = q11EdgeS005G003082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge8 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (-407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-407721086036978075209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH6)) = q11EdgeS005G003082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P05AtanDown ^ 2) 5 0 q11EdgeS005G003082P05AtanH6 q11EdgeS005G003082P05AtanH5 q11EdgeS005G003082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_592349a95cdcdd2f : q11EdgeS005G003082P05AtanH4 = N3.frac (13294514525986588119091055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanH4_exact : hsum (-q11EdgeS005G003082P05AtanDown ^ 2) 4 2 = q11EdgeS005G003082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge8 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (-407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P05AtanH4 = N3.frac (13294514525986588119091055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_592349a95cdcdd2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-407721086036978075209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-407721086036978075209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH5) = N3.frac (-407721086036978075209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-407721086036978075209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294514525986588119091055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH5)) = N3.frac (13294514525986588119091055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294514525986588119091055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294514525986588119091055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH5)) = q11EdgeS005G003082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P05AtanDown ^ 2) 4 1 q11EdgeS005G003082P05AtanH5 q11EdgeS005G003082P05AtanH4 q11EdgeS005G003082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1df9c218da5230ee : q11EdgeS005G003082P05AtanH3 = N3.frac (144650718918453301474753281397686867451773757666159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanH3_exact : hsum (-q11EdgeS005G003082P05AtanDown ^ 2) 3 3 = q11EdgeS005G003082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge8 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (-407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P05AtanH3 = N3.frac (144650718918453301474753281397686867451773757666159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1df9c218da5230ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P05AtanH4 = N3.frac (13294514525986588119091055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_592349a95cdcdd2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-407721086036978075209 : Int) * (13294514525986588119091055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5420453900869632487359577317878784880509155495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH4) = N3.frac (-5420453900869632487359577317878784880509155495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5420453900869632487359577317878784880509155495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144650718918453301474753281397686867451773757666159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH4)) = N3.frac (144650718918453301474753281397686867451773757666159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144650718918453301474753281397686867451773757666159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144650718918453301474753281397686867451773757666159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH4)) = q11EdgeS005G003082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P05AtanDown ^ 2) 3 2 q11EdgeS005G003082P05AtanH4 q11EdgeS005G003082P05AtanH3 q11EdgeS005G003082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a54e2861e43b815 : q11EdgeS005G003082P05AtanH2 = N3.frac (1224130130150353033247821296540875450143748248261177885592672568656704743613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanH2_exact : hsum (-q11EdgeS005G003082P05AtanDown ^ 2) 2 4 = q11EdgeS005G003082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge8 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (-407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P05AtanH2 = N3.frac (1224130130150353033247821296540875450143748248261177885592672568656704743613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a54e2861e43b815
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P05AtanH3 = N3.frac (144650718918453301474753281397686867451773757666159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1df9c218da5230ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-407721086036978075209 : Int) * (144650718918453301474753281397686867451773757666159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-58977148213461430680774294793416264939618454725210477120105767816152231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH3) = N3.frac (-58977148213461430680774294793416264939618454725210477120105767816152231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-58977148213461430680774294793416264939618454725210477120105767816152231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224130130150353033247821296540875450143748248261177885592672568656704743613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH3)) = N3.frac (1224130130150353033247821296540875450143748248261177885592672568656704743613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224130130150353033247821296540875450143748248261177885592672568656704743613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224130130150353033247821296540875450143748248261177885592672568656704743613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH3)) = q11EdgeS005G003082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P05AtanDown ^ 2) 2 3 q11EdgeS005G003082P05AtanH3 q11EdgeS005G003082P05AtanH2 q11EdgeS005G003082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8cd035241a0eb78 : q11EdgeS005G003082P05AtanH1 = N3.frac (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanH1_exact : hsum (-q11EdgeS005G003082P05AtanDown ^ 2) 1 5 = q11EdgeS005G003082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge8 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (-407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P05AtanH1 = N3.frac (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8cd035241a0eb78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P05AtanH2 = N3.frac (1224130130150353033247821296540875450143748248261177885592672568656704743613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a54e2861e43b815
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-407721086036978075209 : Int) * (1224130130150353033247821296540875450143748248261177885592672568656704743613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-499103666115489258017498519100912995362228275829762311738392052663494663030342767829428576390117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH2) = N3.frac (-499103666115489258017498519100912995362228275829762311738392052663494663030342767829428576390117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-499103666115489258017498519100912995362228275829762311738392052663494663030342767829428576390117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH2)) = N3.frac (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH2)) = q11EdgeS005G003082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P05AtanDown ^ 2) 1 4 q11EdgeS005G003082P05AtanH2 q11EdgeS005G003082P05AtanH1 q11EdgeS005G003082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76b3327f45c80f02 : q11EdgeS005G003082P05AtanH0 = N3.frac (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanH0_exact : hsum (-q11EdgeS005G003082P05AtanDown ^ 2) 0 6 = q11EdgeS005G003082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge8 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (-407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P05AtanH0 = N3.frac (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76b3327f45c80f02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P05AtanH1 = N3.frac (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8cd035241a0eb78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-407721086036978075209 : Int) * (2466565922822535655908232572106731779370761495046104186977094664982000288613609492508691781835355163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1005670936835005283102715113684188758249385516719943632442864215479756133007871361969166435884128807048975001272640454067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH1) = N3.frac (-1005670936835005283102715113684188758249385516719943632442864215479756133007871361969166435884128807048975001272640454067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1005670936835005283102715113684188758249385516719943632442864215479756133007871361969166435884128807048975001272640454067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH1)) = N3.frac (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P05AtanDown ^ 2)) * q11EdgeS005G003082P05AtanH1)) = q11EdgeS005G003082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P05AtanDown ^ 2) 0 5 q11EdgeS005G003082P05AtanH1 q11EdgeS005G003082P05AtanH0 q11EdgeS005G003082P05AtanH1_exact hBridge33
theorem q11EdgeS005G003082P05AtanP0_exact : (q11EdgeS005G003082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0dc0ef29d381c47a : q11EdgeS005G003082P05AtanP1 = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanP1_exact : (q11EdgeS005G003082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P05AtanP1 = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dc0ef29d381c47a
  have hBridge2 : q11EdgeS005G003082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge10 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (407721086036978075209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P05AtanP0 * (q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407721086036978075209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (407721086036978075209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P05AtanP0 * (q11EdgeS005G003082P05AtanDown ^ 2)) = q11EdgeS005G003082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05AtanDown ^ 2) 0 q11EdgeS005G003082P05AtanP0 q11EdgeS005G003082P05AtanP1 q11EdgeS005G003082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec96a60160434703 : q11EdgeS005G003082P05AtanP2 = N3.frac (166236483999172877966173691994162460393681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanP2_exact : (q11EdgeS005G003082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P05AtanP2 = N3.frac (166236483999172877966173691994162460393681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec96a60160434703
  have hBridge2 : q11EdgeS005G003082P05AtanP1 = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dc0ef29d381c47a
  have hBridge3 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge10 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407721086036978075209 : Int) * (407721086036978075209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (166236483999172877966173691994162460393681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P05AtanP1 * (q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (166236483999172877966173691994162460393681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166236483999172877966173691994162460393681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (166236483999172877966173691994162460393681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P05AtanP1 * (q11EdgeS005G003082P05AtanDown ^ 2)) = q11EdgeS005G003082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05AtanDown ^ 2) 1 q11EdgeS005G003082P05AtanP1 q11EdgeS005G003082P05AtanP2 q11EdgeS005G003082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d092f345e006744 : q11EdgeS005G003082P05AtanP3 = N3.frac (67778119795111494113914948739715573752660945506968019766354329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanP3_exact : (q11EdgeS005G003082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P05AtanP3 = N3.frac (67778119795111494113914948739715573752660945506968019766354329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d092f345e006744
  have hBridge2 : q11EdgeS005G003082P05AtanP2 = N3.frac (166236483999172877966173691994162460393681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec96a60160434703
  have hBridge3 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge10 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166236483999172877966173691994162460393681 : Int) * (407721086036978075209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (67778119795111494113914948739715573752660945506968019766354329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P05AtanP2 * (q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (67778119795111494113914948739715573752660945506968019766354329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67778119795111494113914948739715573752660945506968019766354329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (67778119795111494113914948739715573752660945506968019766354329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P05AtanP2 * (q11EdgeS005G003082P05AtanDown ^ 2)) = q11EdgeS005G003082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05AtanDown ^ 2) 2 q11EdgeS005G003082P05AtanP2 q11EdgeS005G003082P05AtanP3 q11EdgeS005G003082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4beb0eea57b3cb56 : q11EdgeS005G003082P05AtanP4 = N3.frac (27634568612407260282516255111675872849474598343382304393241167349159342985504729761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanP4_exact : (q11EdgeS005G003082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P05AtanP4 = N3.frac (27634568612407260282516255111675872849474598343382304393241167349159342985504729761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4beb0eea57b3cb56
  have hBridge2 : q11EdgeS005G003082P05AtanP3 = N3.frac (67778119795111494113914948739715573752660945506968019766354329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d092f345e006744
  have hBridge3 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge10 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67778119795111494113914948739715573752660945506968019766354329 : Int) * (407721086036978075209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27634568612407260282516255111675872849474598343382304393241167349159342985504729761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P05AtanP3 * (q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (27634568612407260282516255111675872849474598343382304393241167349159342985504729761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27634568612407260282516255111675872849474598343382304393241167349159342985504729761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27634568612407260282516255111675872849474598343382304393241167349159342985504729761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P05AtanP3 * (q11EdgeS005G003082P05AtanDown ^ 2)) = q11EdgeS005G003082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05AtanDown ^ 2) 3 q11EdgeS005G003082P05AtanP3 q11EdgeS005G003082P05AtanP4 q11EdgeS005G003082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_044af3969be059f2 : q11EdgeS005G003082P05AtanP5 = N3.frac (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanP5_exact : (q11EdgeS005G003082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P05AtanP5 = N3.frac (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_044af3969be059f2
  have hBridge2 : q11EdgeS005G003082P05AtanP4 = N3.frac (27634568612407260282516255111675872849474598343382304393241167349159342985504729761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4beb0eea57b3cb56
  have hBridge3 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge10 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27634568612407260282516255111675872849474598343382304393241167349159342985504729761 : Int) * (407721086036978075209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P05AtanP4 * (q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P05AtanP4 * (q11EdgeS005G003082P05AtanDown ^ 2)) = q11EdgeS005G003082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05AtanDown ^ 2) 4 q11EdgeS005G003082P05AtanP4 q11EdgeS005G003082P05AtanP5 q11EdgeS005G003082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ad071a4b58715b6 : q11EdgeS005G003082P05AtanP6 = N3.frac (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanP6_exact : (q11EdgeS005G003082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P05AtanP6 = N3.frac (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ad071a4b58715b6
  have hBridge2 : q11EdgeS005G003082P05AtanP5 = N3.frac (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_044af3969be059f2
  have hBridge3 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20192104547 : Int) * (-20192104547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (407721086036978075209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P05AtanDown ^ 2) = (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanDown) := pow_two q11EdgeS005G003082P05AtanDown
  have hBridge10 : (q11EdgeS005G003082P05AtanDown ^ 2) = N3.frac (407721086036978075209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11267196326814074393190060788050062827470278886236226894071517470799991506608640024134460939927478595049 : Int) * (407721086036978075209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P05AtanP5 * (q11EdgeS005G003082P05AtanDown ^ 2)) = N3.frac (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P05AtanP5 * (q11EdgeS005G003082P05AtanDown ^ 2)) = q11EdgeS005G003082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P05AtanDown ^ 2) 5 q11EdgeS005G003082P05AtanP5 q11EdgeS005G003082P05AtanP6 q11EdgeS005G003082P05AtanP5_exact hBridge19
def q11EdgeS005G003082P05AtanSeries : QI := ⟨((-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883 : Rat) / (45045 * 2 ^ 520)), ((-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G003082P05AtanShifted : QI := ⟨((6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G003082P05AtanPositive : QI := ⟨((6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G003082P05AtanValue : QI := ⟨((244798051135 : Rat) / 549755813888), ((3824969549 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_39228fca3d8281aa : q11EdgeS005G003082P05AtanSeries.lo = N3.frac (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f483393e7b92cac : q11EdgeS005G003082P05AtanSeries.hi = N3.frac (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanSeries_exact : atser q11EdgeS005G003082P05AtanRatio = q11EdgeS005G003082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P05AtanRatio q11EdgeS005G003082P05AtanDown q11EdgeS005G003082P05AtanUp q11EdgeS005G003082P05AtanH0 q11EdgeS005G003082P05AtanP6 q11EdgeS005G003082P05AtanSeries
    q11EdgeS005G003082P05AtanDown_exact q11EdgeS005G003082P05AtanUp_exact q11EdgeS005G003082P05AtanH0_exact q11EdgeS005G003082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P05AtanDown = N3.frac (-20192104547) (1099511627776) := by simp only [q11EdgeS005G003082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P05AtanUp = N3.frac (-10096052273) (549755813888) := by simp only [q11EdgeS005G003082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P05AtanH0 = N3.frac (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76b3327f45c80f02
  have hBridge7 : q11EdgeS005G003082P05AtanP6 = N3.frac (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ad071a4b58715b6
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-20192104547 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20192104547 : Int) * (8946490156634303257874657215876751955794181186636539528325791806197864254155346868029751982679793457118355515884297424093773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-180648464571466257029507779524771323758182828934825525446252456027303237588018943138305763940750922710500395929449852742944261147685831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanH0) = N3.frac (-180648464571466257029507779524771323758182828934825525446252456027303237588018943138305763940750922710500395929449852742944261147685831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G003082P05AtanDown) = N3.frac (20192104547) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20192104547) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20192104547 : Int) * (4593873522960484564843741975180890543636209771910476045660694017891910875125250434951104135793464005780443637707459577040241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (92759974451313309283104638681544821093666013249239356238519879297850952936135318502089917543025710004000130260630015181372947098075827 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G003082P05AtanDown) * q11EdgeS005G003082P05AtanP6) = N3.frac (92759974451313309283104638681544821093666013249239356238519879297850952936135318502089917543025710004000130260630015181372947098075827) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (92759974451313309283104638681544821093666013249239356238519879297850952936135318502089917543025710004000130260630015181372947098075827 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (92759974451313309283104638681544821093666013249239356238519879297850952936135318502089917543025710004000130260630015181372947098075827 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G003082P05AtanDown) * q11EdgeS005G003082P05AtanP6) / (13 : Rat)) = N3.frac (92759974451313309283104638681544821093666013249239356238519879297850952936135318502089917543025710004000130260630015181372947098075827) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-180648464571466257029507779524771323758182828934825525446252456027303237588018943138305763940750922710500395929449852742944261147685831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (92759974451313309283104638681544821093666013249239356238519879297850952936135318502089917543025710004000130260630015181372947098075827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanH0) - (((-q11EdgeS005G003082P05AtanDown) * q11EdgeS005G003082P05AtanP6) / (13 : Rat))) = N3.frac (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-180648464571466257029507779524771323758182828934825525446252456027303237588018943138305763940750922710500395929449852742944261147685831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (92759974451313309283104638681544821093666013249239356238519879297850952936135318502089917543025710004000130260630015181372947098075827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2839077710224393891522563515937440646929715350572813673634616818035820295956300840890339827243772148707482506455474498668262562681758950532184131168708351358773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanH0) + (((-q11EdgeS005G003082P05AtanDown) * q11EdgeS005G003082P05AtanP6) / (13 : Rat))) = N3.frac (-2839077710224393891522563515937440646929715350572813673634616818035820295956300840890339827243772148707482506455474498668262562681758950532184131168708351358773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-10096052273 : Int) * 1099511627776 - (-20192104547 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G003082P05AtanUp - q11EdgeS005G003082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2839077710224393891522563515937440646929715350572813673634616818035820295956300840890339827243772148707482506455474498668262562681758950532184131168708351358773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanH0) + (((-q11EdgeS005G003082P05AtanDown) * q11EdgeS005G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P05AtanUp - q11EdgeS005G003082P05AtanDown)) = N3.frac (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G003082P05AtanSeries.lo = N3.frac (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39228fca3d8281aa
  have hBridge53 : q11EdgeS005G003082P05AtanSeries.hi = N3.frac (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f483393e7b92cac
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanH0) - (((-q11EdgeS005G003082P05AtanDown) * q11EdgeS005G003082P05AtanP6) / (13 : Rat))) = q11EdgeS005G003082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G003082P05AtanDown * q11EdgeS005G003082P05AtanH0) + (((-q11EdgeS005G003082P05AtanDown) * q11EdgeS005G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P05AtanUp - q11EdgeS005G003082P05AtanDown)) = q11EdgeS005G003082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9939eb76dca22303 : q11EdgeS005G003082P05AtanShifted.lo = N3.frac (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c21856fcba0eedc : q11EdgeS005G003082P05AtanShifted.hi = N3.frac (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanShifted_exact : atanS q11EdgeS005G003082P05AtanReduced = q11EdgeS005G003082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P05AtanReduced q11EdgeS005G003082P05AtanRatio q11EdgeS005G003082P05AtanIndex q11EdgeS005G003082P05AtanSeries q11EdgeS005G003082P05AtanShifted
    q11EdgeS005G003082P05AtanIndex_exact q11EdgeS005G003082P05AtanRatio_exact q11EdgeS005G003082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P05AtanSeries.lo = N3.frac (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39228fca3d8281aa
  have hBridge9 : q11EdgeS005G003082P05AtanSeries.hi = N3.frac (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f483393e7b92cac
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2839077710224393891523206342560388248163047265718876779244795923507637524695033783653873934347619566464701989584047666838590283584465116537391045692098016839883 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G003082P05AtanSeries.lo) = N3.frac (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2839077710083774728073579645874856599713682174330368070298273192545369570709975970915203484885452960294987510614580094555898801353433496467710590357086510380853 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G003082P05AtanSeries.hi) = N3.frac (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P05AtanShifted.lo = N3.frac (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9939eb76dca22303
  have hBridge21 : q11EdgeS005G003082P05AtanShifted.hi = N3.frac (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c21856fcba0eedc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G003082P05AtanSeries.lo) = q11EdgeS005G003082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G003082P05AtanSeries.hi) = q11EdgeS005G003082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c4bdea624429531 : q11EdgeS005G003082P05AtanPositive.lo = N3.frac (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15d6679cb84a4b79 : q11EdgeS005G003082P05AtanPositive.hi = N3.frac (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P05AtanPositive_exact : atanP q11EdgeS005G003082P05AtanMagnitude = q11EdgeS005G003082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P05AtanMagnitude q11EdgeS005G003082P05AtanReduced q11EdgeS005G003082P05AtanShifted q11EdgeS005G003082P05AtanPositive
    q11EdgeS005G003082P05AtanReduced_exact q11EdgeS005G003082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P05AtanMagnitude = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2186763076885165266637 : Int) * 1 ≤ (1 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P05AtanShifted.lo = N3.frac (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9939eb76dca22303
  have hBridge10 : q11EdgeS005G003082P05AtanShifted.hi = N3.frac (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c21856fcba0eedc
  have hBridge11 : q11EdgeS005G003082P05AtanPositive.lo = N3.frac (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4bdea624429531
  have hBridge12 : q11EdgeS005G003082P05AtanPositive.hi = N3.frac (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15d6679cb84a4b79
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P05AtanShifted.lo = q11EdgeS005G003082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P05AtanShifted.hi = q11EdgeS005G003082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P05AtanValue_exact : atanI q11EdgeS005G003082P05AtanArgument = q11EdgeS005G003082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P05AtanArgument q11EdgeS005G003082P05AtanMagnitude q11EdgeS005G003082P05AtanPositive q11EdgeS005G003082P05AtanValue
    q11EdgeS005G003082P05AtanMagnitude_exact q11EdgeS005G003082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P05AtanArgument = N3.frac (2186763076885165266637) (4581977695525000000000) := by simp only [q11EdgeS005G003082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4581977695525000000000 ≤ (2186763076885165266637 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P05AtanPositive.lo = N3.frac (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4bdea624429531
  have hBridge10 : q11EdgeS005G003082P05AtanPositive.hi = N3.frac (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15d6679cb84a4b79
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (489596102270 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3024388144177597646342820059943753018051527959483075749466534689508846498122074501081730047646120324801874681808792461691535628127084930089177588450025631524392176848667148288 rfl
  have hInt13 : (6565722878372134741563868318201656457707345868019628585425975370237372286374339012454410523514663835418249269914074924782860264761535586807526092939227147766453109826692882213 : Int) * 1099511627776 < ((489596102270 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11720599849090573407131592929416167363108336136917909594760951278080188187782782031389960083235914951084294386843801878169483503983855822919540764076318560475607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P05AtanPositive.lo) = N3.frac (489596102270) 1099511627776 := root129_rdn_cert (489596102270 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((489596102272 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604877632091457730651414587224806841993711777787166570980188742549058539741529279168378945869446603069705922674240696515618719660132559594908206792275330566031576263406125055 rfl
  have hInt17 : (1313144575677109046007251490750351419901360015128733063194251043047523009789290116486208658921420321912363172397050389590993737949948609207491041938937484388978234471293064031 : Int) * 1099511627776 ≤ (489596102272 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2344119966562176480043468010647177234238261041493030497865308450968748397439442027325959080306960452107527891056278171456585106762055591006835463712993507833968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G003082P05AtanPositive.hi) = N3.frac (489596102272) 1099511627776 := root129_rup_cert (489596102272 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P05AtanValue.lo = N3.frac (244798051135) (549755813888) := by simp only [q11EdgeS005G003082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P05AtanValue.hi = N3.frac (3824969549) (8589934592) := by simp only [q11EdgeS005G003082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (489596102270 : Int) * 549755813888 = (244798051135 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P05AtanPositive.lo) = q11EdgeS005G003082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (489596102272 : Int) * 8589934592 = (3824969549 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P05AtanPositive.hi) = q11EdgeS005G003082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P05 : EV := ⟨⟨((42919178711 : Rat) / 549755813888), ((42919178715 : Rat) / 549755813888)⟩, ⟨((469286240811 : Rat) / 2199023255552), ((234643120415 : Rat) / 1099511627776)⟩, ⟨((244798051135 : Rat) / 549755813888), ((3824969549 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS005G003082P05AtU_exact : edge q11EdgeS005G003082P05U q11EdgeS005G003082Y = q11EdgeS005G003082P05 := by
  refine q11Edge082_exact q11EdgeS005G003082P05U q11EdgeS005G003082Y q11EdgeS005G003082P05LogArgument q11EdgeS005G003082P05AtanArgument q11EdgeS005G003082P05LogValue q11EdgeS005G003082P05AtanValue q11EdgeS005G003082P05
    q11EdgeS005G003082P05LogArgument_exact q11EdgeS005G003082P05AtanArgument_exact q11EdgeS005G003082P05LogValue_exact q11EdgeS005G003082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P05U = N3.frac (2186763076885165266637) (4101382094337529002500) := by simp only [q11EdgeS005G003082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (4101382094337529002500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 4101382094337529002500 ≤ (2186763076885165266637 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P05LogValue.lo = N3.frac (469286240811) (1099511627776) := by simp only [q11EdgeS005G003082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P05LogValue.hi = N3.frac (234643120415) (549755813888) := by simp only [q11EdgeS005G003082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (469286240811 : Int) * (2199023255552 : Int) = (469286240811 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.lo) = N3.frac (469286240811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (234643120415 : Int) * (1099511627776 : Int) = (234643120415 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.hi) = N3.frac (234643120415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P05AtanValue.lo = N3.frac (244798051135) (549755813888) := by simp only [q11EdgeS005G003082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P05AtanValue.hi = N3.frac (3824969549) (8589934592) := by simp only [q11EdgeS005G003082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((469286240811 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1729737014741 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1729737014741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2186763076885165266637 : Int) * (-1729737014741 : Int) * (9019034605352793011808769146880000 : Int) = (-3782525036557189629181105664496017 : Int) * 4101382094337529002500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.lo) - (1 : Rat))) = N3.frac (-3782525036557189629181105664496017) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (244798051135 : Int) * (7046120785431869540475600896 : Int) = (3505185031901745033346484375 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.lo) = N3.frac (3505185031901745033346484375) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3782525036557189629181105664496017 : Int) * 7046120785431869540475600896 + (3505185031901745033346484375 : Int) * 9019034605352793011808769146880000) * (9019034605352793011808769146880000 : Int) = (704111804277044013502394335503983 : Int) * 9019034605352793011808769146880000 * 7046120785431869540475600896 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.lo)) = N3.frac (704111804277044013502394335503983) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((234643120415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-864868507361 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.hi) - (1 : Rat)) = N3.frac (-864868507361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4509517302676396505904384573440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2186763076885165266637 : Int) * (-864868507361 : Int) * (4509517302676396505904384573440000 : Int) = (-1891262518257820565360143762214957 : Int) * 4101382094337529002500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1891262518257820565360143762214957) (4509517302676396505904384573440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (110095637272372961569931264 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (3824969549 : Int) * (110095637272372961569931264 : Int) = (54768516123688495525703125 : Int) * 1640552837735011601 * 8589934592 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.hi) = N3.frac (54768516123688495525703125) (110095637272372961569931264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4509517302676396505904384573440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (110095637272372961569931264 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4509517302676396505904384573440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1891262518257820565360143762214957 : Int) * 110095637272372961569931264 + (54768516123688495525703125 : Int) * 4509517302676396505904384573440000) * (4509517302676396505904384573440000 : Int) = (352055902168460211372656237785043 : Int) * 4509517302676396505904384573440000 * 110095637272372961569931264 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.hi)) = N3.frac (352055902168460211372656237785043) (4509517302676396505904384573440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9019034605352793011808769146880000 : Nat) := by decide +kernel
  have hInt79 : (85838357422 : Int) * 9019034605352793011808769146880000 ≤ (704111804277044013502394335503983 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (704111804277044013502394335503983 : Int) * 1099511627776 < ((85838357422 : Int)+1) * 9019034605352793011808769146880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.lo))) = N3.frac (85838357422) 1099511627776 := root129_rdn_cert (85838357422 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4509517302676396505904384573440000 : Nat) := by decide +kernel
  have hInt83 : ((85838357430 : Int)-1) * 4509517302676396505904384573440000 < (352055902168460211372656237785043 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (352055902168460211372656237785043 : Int) * 1099511627776 ≤ (85838357430 : Int) * 4509517302676396505904384573440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.hi))) = N3.frac (85838357430) 1099511627776 := root129_rup_cert (85838357430 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P05.g.lo = N3.frac (42919178711) (549755813888) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (85838357422 : Int) * 549755813888 = (42919178711 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.lo))) = q11EdgeS005G003082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P05.g.hi = N3.frac (42919178715) (549755813888) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (85838357430 : Int) * 549755813888 = (42919178715 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P05AtanValue.hi))) = q11EdgeS005G003082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P05.l.lo = N3.frac (469286240811) (2199023255552) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (469286240811 : Int) * 2199023255552 = (469286240811 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.lo) = q11EdgeS005G003082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P05.l.hi = N3.frac (234643120415) (1099511627776) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (234643120415 : Int) * 1099511627776 = (234643120415 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P05LogValue.hi) = q11EdgeS005G003082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P05.a.lo = N3.frac (244798051135) (549755813888) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (244798051135 : Int) * 549755813888 = (244798051135 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P05AtanValue.lo = q11EdgeS005G003082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P05.a.hi = N3.frac (3824969549) (8589934592) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (3824969549 : Int) * 8589934592 = (3824969549 : Int) * 8589934592 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P05AtanValue.hi = q11EdgeS005G003082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P05_exact : edge (q11EdgeS005G003082X - pinnedEdge 5) q11EdgeS005G003082Y = q11EdgeS005G003082P05 := by
  rw [q11EdgeS005G003082P05U_exact]
  exact q11EdgeS005G003082P05AtU_exact

end Li2Lean.P0.Q11Data
end
