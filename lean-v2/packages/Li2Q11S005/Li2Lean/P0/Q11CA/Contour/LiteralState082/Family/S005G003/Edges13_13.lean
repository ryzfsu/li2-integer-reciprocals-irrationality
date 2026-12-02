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

def q11EdgeS005G003082F04U : Rat := ((48463383667898767310149 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082F04LogArgument : Rat := ((2432677634951111335268127422550558468758402201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082F04AtanArgument : Rat := ((48463383667898767310149 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082F04U_exact : q11EdgeS005G003082X + frequencyEdge 4 = q11EdgeS005G003082F04U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 2 + (9 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (48463383667898767310149 : Int) * 8202764188675058005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X + frequencyEdge 4) = N3.frac (48463383667898767310149) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082F04U = N3.frac (48463383667898767310149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (48463383667898767310149 : Int) * 8202764188675058005000 = (48463383667898767310149 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X + frequencyEdge 4) = q11EdgeS005G003082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082F04LogArgument_exact : q11EdgeS005G003082F04U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082F04LogArgument := by
  have hBridge1 : q11EdgeS005G003082F04U = N3.frac (48463383667898767310149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (48463383667898767310149 : Int) * (48463383667898767310149 : Int) * (67285340335009982600929153190114580025000000 : Int) = (2348699556541956976848024922550558468758402201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04U * q11EdgeS005G003082F04U) = N3.frac (2348699556541956976848024922550558468758402201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04U ^ 2) = (q11EdgeS005G003082F04U * q11EdgeS005G003082F04U) := pow_two q11EdgeS005G003082F04U
  have hBridge8 : (q11EdgeS005G003082F04U ^ 2) = N3.frac (2348699556541956976848024922550558468758402201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2348699556541956976848024922550558468758402201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (2432677634951111335268127422550558468758402201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082F04U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (2432677634951111335268127422550558468758402201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082F04LogArgument = N3.frac (2432677634951111335268127422550558468758402201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2432677634951111335268127422550558468758402201 : Int) * 67285340335009982600929153190114580025000000 = (2432677634951111335268127422550558468758402201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082F04U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082F04AtanArgument_exact : q11EdgeS005G003082F04U / q11EdgeS005G003082Y = q11EdgeS005G003082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G003082F04U = N3.frac (48463383667898767310149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (48463383667898767310149 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (48463383667898767310149 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F04U / q11EdgeS005G003082Y) = N3.frac (48463383667898767310149) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082F04AtanArgument = N3.frac (48463383667898767310149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (48463383667898767310149 : Int) * 9163955391050000000000 = (48463383667898767310149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F04U / q11EdgeS005G003082Y) = q11EdgeS005G003082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082F04LogK : Int := 5
def q11EdgeS005G003082F04LogDown : Rat := ((621132082073 : Rat) / 549755813888)
def q11EdgeS005G003082F04LogUp : Rat := ((1242264164147 : Rat) / 1099511627776)
def q11EdgeS005G003082F04LogY : Rat := ((71376268185 : Rat) / 1170887895961)
theorem q11EdgeS005G003082F04LogK_exact : logRed q11EdgeS005G003082F04LogArgument = q11EdgeS005G003082F04LogK := by
  have hBridge1 : q11EdgeS005G003082F04LogArgument = N3.frac (2432677634951111335268127422550558468758402201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8521728483229522466899610726399470516562199 : Int) * 2432677634951111335268127422550558468758402201 + (308100073345274256464465053454381095277314027 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082F04LogArgument.num = (2432677634951111335268127422550558468758402201 : Int) ∧ q11EdgeS005G003082F04LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-8521728483229522466899610726399470516562199) (308100073345274256464465053454381095277314027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2432677634951111335268127422550558468758402201 := by decide +kernel
  have hInt6 : (2432677634951111335268127422550558468758402201 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2432677634951111335268127422550558468758402201 = 150 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2432677634951111335268127422550558468758402201 : Int) * 1 * (2153130890720319443229732902083666560800000000 : Int) = (2432677634951111335268127422550558468758402201 : Int) * 67285340335009982600929153190114580025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F04LogArgument / pow2z (5 : Int)) = N3.frac (2432677634951111335268127422550558468758402201) (2153130890720319443229732902083666560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2432677634951111335268127422550558468758402201 : Int) * 3 ≤ (4 : Int) * 2153130890720319443229732902083666560800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2153130890720319443229732902083666560800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2153130890720319443229732902083666560800000000 ≤ (2432677634951111335268127422550558468758402201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 145 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2432677634951111335268127422550558468758402201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G003082F04LogDown_exact : rdn (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK) = q11EdgeS005G003082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogArgument = N3.frac (2432677634951111335268127422550558468758402201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2153130890720319443229732902083666560800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2432677634951111335268127422550558468758402201 : Int) * 1 * (2153130890720319443229732902083666560800000000 : Int) = (2432677634951111335268127422550558468758402201 : Int) * 67285340335009982600929153190114580025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK) = N3.frac (2432677634951111335268127422550558468758402201) (2153130890720319443229732902083666560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2153130890720319443229732902083666560800000000 : Nat) := by decide +kernel
  have hInt17 : (1242264164146 : Int) * 2153130890720319443229732902083666560800000000 ≤ (2432677634951111335268127422550558468758402201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2432677634951111335268127422550558468758402201 : Int) * 1099511627776 < ((1242264164146 : Int)+1) * 2153130890720319443229732902083666560800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK)) = N3.frac (1242264164146) 1099511627776 := root129_rdn_cert (1242264164146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F04LogDown = N3.frac (621132082073) (549755813888) := by simp only [q11EdgeS005G003082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1242264164146 : Int) * 549755813888 = (621132082073 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK)) = q11EdgeS005G003082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F04LogUp_exact : rup (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK) = q11EdgeS005G003082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogArgument = N3.frac (2432677634951111335268127422550558468758402201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2153130890720319443229732902083666560800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2432677634951111335268127422550558468758402201 : Int) * 1 * (2153130890720319443229732902083666560800000000 : Int) = (2432677634951111335268127422550558468758402201 : Int) * 67285340335009982600929153190114580025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK) = N3.frac (2432677634951111335268127422550558468758402201) (2153130890720319443229732902083666560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2153130890720319443229732902083666560800000000 : Nat) := by decide +kernel
  have hInt17 : ((1242264164147 : Int)-1) * 2153130890720319443229732902083666560800000000 < (2432677634951111335268127422550558468758402201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2432677634951111335268127422550558468758402201 : Int) * 1099511627776 ≤ (1242264164147 : Int) * 2153130890720319443229732902083666560800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK)) = N3.frac (1242264164147) 1099511627776 := root129_rup_cert (1242264164147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F04LogUp = N3.frac (1242264164147) (1099511627776) := by simp only [q11EdgeS005G003082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1242264164147 : Int) * 1099511627776 = (1242264164147 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082F04LogArgument / pow2z q11EdgeS005G003082F04LogK)) = q11EdgeS005G003082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F04LogY_exact : logCoordinate q11EdgeS005G003082F04LogDown = q11EdgeS005G003082F04LogY := by
  have hBridge1 : q11EdgeS005G003082F04LogDown = N3.frac (621132082073) (549755813888) := by simp only [q11EdgeS005G003082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((621132082073 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (71376268185 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082F04LogDown - (1 : Rat)) = N3.frac (71376268185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((621132082073 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1170887895961 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F04LogDown + (1 : Rat)) = N3.frac (1170887895961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71376268185 : Int) * 549755813888 * (1170887895961 : Int) = (71376268185 : Int) * 549755813888 * (1170887895961 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082F04LogDown - (1 : Rat)) / (q11EdgeS005G003082F04LogDown + (1 : Rat))) = N3.frac (71376268185) (1170887895961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082F04LogDown = ((q11EdgeS005G003082F04LogDown - (1 : Rat)) / (q11EdgeS005G003082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082F04LogDown = N3.frac (71376268185) (1170887895961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71376268185 : Int) * 1170887895961 = (71376268185 : Int) * 1170887895961 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082F04LogDown = q11EdgeS005G003082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082F04LogH0 : Rat := ((53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436 : Rat) / 53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611)
def q11EdgeS005G003082F04LogH1 : Rat := ((38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651 : Rat) / 116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873)
def q11EdgeS005G003082F04LogH2 : Rat := ((28420985641916295518173818869735924667554233522399825043809686096572494496 : Rat) / 141727650799994776827221355657998532959612873709469415947804305044280586855)
def q11EdgeS005G003082F04LogH3 : Rat := ((2962191405001759331904750753173870601723010956593 : Rat) / 20675401463655781240708514843025097053094477191851)
def q11EdgeS005G003082F04LogH4 : Rat := ((15126614258927906549996756 : Rat) / 135726868025889778451238579)
def q11EdgeS005G003082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F04LogP1 : Rat := ((5094571660017043194225 : Rat) / 1370978464907977560113521)
def q11EdgeS005G003082F04LogP2 : Rat := ((25954660399048811148589411797469391073350625 : Rat) / 1879581951241434658246228622093190641190407017441)
def q11EdgeS005G003082F04LogP3 : Rat := ((132227877314360714552520571213117974159791852563843095923400140625 : Rat) / 2576866378181723215040388284690882417447506794717625744505532818986919761)
def q11EdgeS005G003082F04LogP4 : Rat := ((673644396429952592771649004709191043449580997072097240906834029364387501819064187890625 : Rat) / 3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481)
def q11EdgeS005G003082F04LogP5 : Rat := ((3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625 : Rat) / 4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601)
def q11EdgeS005G003082F04LogP6 : Rat := ((17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625 : Rat) / 6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121)
theorem q11EdgeS005G003082F04LogH6_exact : hsum (q11EdgeS005G003082F04LogY ^ 2) 6 0 = q11EdgeS005G003082F04LogH6 := by
  have hBridge1 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge8 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082F04LogH5_exact : hsum (q11EdgeS005G003082F04LogY ^ 2) 5 1 = q11EdgeS005G003082F04LogH5 := by
  have hBridge1 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge8 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5094571660017043194225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1370978464907977560113521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH6)) = q11EdgeS005G003082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 5 0 q11EdgeS005G003082F04LogH6 q11EdgeS005G003082F04LogH5 q11EdgeS005G003082F04LogH6_exact hBridge32
theorem q11EdgeS005G003082F04LogH4_exact : hsum (q11EdgeS005G003082F04LogY ^ 2) 4 2 = q11EdgeS005G003082F04LogH4 := by
  have hBridge1 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge8 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogH4 = N3.frac (15126614258927906549996756) (135726868025889778451238579) := by simp only [q11EdgeS005G003082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15080763113987753161248731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5094571660017043194225 : Int) * (1 : Int) * (15080763113987753161248731 : Int) = (5094571660017043194225 : Int) * 1370978464907977560113521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH5) = N3.frac (5094571660017043194225) (15080763113987753161248731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15080763113987753161248731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (135726868025889778451238579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15080763113987753161248731 + (5094571660017043194225 : Int) * 9) * (135726868025889778451238579 : Int) = (15126614258927906549996756 : Int) * 9 * 15080763113987753161248731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH5)) = N3.frac (15126614258927906549996756) (135726868025889778451238579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135726868025889778451238579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135726868025889778451238579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15126614258927906549996756 : Int) * 135726868025889778451238579 = (15126614258927906549996756 : Int) * 135726868025889778451238579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH5)) = q11EdgeS005G003082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 4 1 q11EdgeS005G003082F04LogH5 q11EdgeS005G003082F04LogH4 q11EdgeS005G003082F04LogH5_exact hBridge32
theorem q11EdgeS005G003082F04LogH3_exact : hsum (q11EdgeS005G003082F04LogY ^ 2) 3 3 = q11EdgeS005G003082F04LogH3 := by
  have hBridge1 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge8 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogH3 = N3.frac (2962191405001759331904750753173870601723010956593) (20675401463655781240708514843025097053094477191851) := by simp only [q11EdgeS005G003082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F04LogH4 = N3.frac (15126614258927906549996756) (135726868025889778451238579) := by simp only [q11EdgeS005G003082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135726868025889778451238579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20675401463655781240708514843025097053094477191851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5094571660017043194225 : Int) * (15126614258927906549996756 : Int) * (20675401463655781240708514843025097053094477191851 : Int) = (8562624479504868946391489884571022709514214900 : Int) * 1370978464907977560113521 * 135726868025889778451238579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH4) = N3.frac (8562624479504868946391489884571022709514214900) (20675401463655781240708514843025097053094477191851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20675401463655781240708514843025097053094477191851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20675401463655781240708514843025097053094477191851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20675401463655781240708514843025097053094477191851 + (8562624479504868946391489884571022709514214900 : Int) * 7) * (20675401463655781240708514843025097053094477191851 : Int) = (2962191405001759331904750753173870601723010956593 : Int) * 7 * 20675401463655781240708514843025097053094477191851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH4)) = N3.frac (2962191405001759331904750753173870601723010956593) (20675401463655781240708514843025097053094477191851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20675401463655781240708514843025097053094477191851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20675401463655781240708514843025097053094477191851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2962191405001759331904750753173870601723010956593 : Int) * 20675401463655781240708514843025097053094477191851 = (2962191405001759331904750753173870601723010956593 : Int) * 20675401463655781240708514843025097053094477191851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH4)) = q11EdgeS005G003082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 3 2 q11EdgeS005G003082F04LogH4 q11EdgeS005G003082F04LogH3 q11EdgeS005G003082F04LogH4_exact hBridge32
theorem q11EdgeS005G003082F04LogH2_exact : hsum (q11EdgeS005G003082F04LogY ^ 2) 2 4 = q11EdgeS005G003082F04LogH2 := by
  have hBridge1 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge8 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogH2 = N3.frac (28420985641916295518173818869735924667554233522399825043809686096572494496) (141727650799994776827221355657998532959612873709469415947804305044280586855) := by simp only [q11EdgeS005G003082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F04LogH3 = N3.frac (2962191405001759331904750753173870601723010956593) (20675401463655781240708514843025097053094477191851) := by simp only [q11EdgeS005G003082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20675401463655781240708514843025097053094477191851 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28345530159998955365444271131599706591922574741893883189560861008856117371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5094571660017043194225 : Int) * (2962191405001759331904750753173870601723010956593 : Int) * (28345530159998955365444271131599706591922574741893883189560861008856117371 : Int) = (15091096383468030545909547627243615126331756101188370849765017543275425 : Int) * 1370978464907977560113521 * 20675401463655781240708514843025097053094477191851 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH3) = N3.frac (15091096383468030545909547627243615126331756101188370849765017543275425) (28345530159998955365444271131599706591922574741893883189560861008856117371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28345530159998955365444271131599706591922574741893883189560861008856117371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (141727650799994776827221355657998532959612873709469415947804305044280586855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28345530159998955365444271131599706591922574741893883189560861008856117371 + (15091096383468030545909547627243615126331756101188370849765017543275425 : Int) * 5) * (141727650799994776827221355657998532959612873709469415947804305044280586855 : Int) = (28420985641916295518173818869735924667554233522399825043809686096572494496 : Int) * 5 * 28345530159998955365444271131599706591922574741893883189560861008856117371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH3)) = N3.frac (28420985641916295518173818869735924667554233522399825043809686096572494496) (141727650799994776827221355657998532959612873709469415947804305044280586855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141727650799994776827221355657998532959612873709469415947804305044280586855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (141727650799994776827221355657998532959612873709469415947804305044280586855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28420985641916295518173818869735924667554233522399825043809686096572494496 : Int) * 141727650799994776827221355657998532959612873709469415947804305044280586855 = (28420985641916295518173818869735924667554233522399825043809686096572494496 : Int) * 141727650799994776827221355657998532959612873709469415947804305044280586855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH3)) = q11EdgeS005G003082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 2 3 q11EdgeS005G003082F04LogH3 q11EdgeS005G003082F04LogH2 q11EdgeS005G003082F04LogH3_exact hBridge32
theorem q11EdgeS005G003082F04LogH1_exact : hsum (q11EdgeS005G003082F04LogY ^ 2) 1 5 = q11EdgeS005G003082F04LogH1 := by
  have hBridge1 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge8 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogH1 = N3.frac (38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651) (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873) := by simp only [q11EdgeS005G003082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F04LogH2 = N3.frac (28420985641916295518173818869735924667554233522399825043809686096572494496) (141727650799994776827221355657998532959612873709469415947804305044280586855) := by simp only [q11EdgeS005G003082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (141727650799994776827221355657998532959612873709469415947804305044280586855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38861111425758147383321419538158346636333625917746977841303650505096073754179752488180550060073291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5094571660017043194225 : Int) * (28420985641916295518173818869735924667554233522399825043809686096572494496 : Int) * (38861111425758147383321419538158346636333625917746977841303650505096073754179752488180550060073291 : Int) = (28958549600211610323486893658687721381504719790961843842958870265484384241781550098097614297120 : Int) * 1370978464907977560113521 * 141727650799994776827221355657998532959612873709469415947804305044280586855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH2) = N3.frac (28958549600211610323486893658687721381504719790961843842958870265484384241781550098097614297120) (38861111425758147383321419538158346636333625917746977841303650505096073754179752488180550060073291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38861111425758147383321419538158346636333625917746977841303650505096073754179752488180550060073291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38861111425758147383321419538158346636333625917746977841303650505096073754179752488180550060073291 + (28958549600211610323486893658687721381504719790961843842958870265484384241781550098097614297120 : Int) * 3) * (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 : Int) = (38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651 : Int) * 3 * 38861111425758147383321419538158346636333625917746977841303650505096073754179752488180550060073291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH2)) = N3.frac (38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651) (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651 : Int) * 116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 = (38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651 : Int) * 116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH2)) = q11EdgeS005G003082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 1 4 q11EdgeS005G003082F04LogH2 q11EdgeS005G003082F04LogH1 q11EdgeS005G003082F04LogH2_exact hBridge32
theorem q11EdgeS005G003082F04LogH0_exact : hsum (q11EdgeS005G003082F04LogY ^ 2) 0 6 = q11EdgeS005G003082F04LogH0 := by
  have hBridge1 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge8 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F04LogH0 = N3.frac (53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436) (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611) := by simp only [q11EdgeS005G003082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F04LogH1 = N3.frac (38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651) (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873) := by simp only [q11EdgeS005G003082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5094571660017043194225 : Int) * (38947987074558782214291880219134409800478140077119863372832527115892526906905097138474842902964651 : Int) * (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) = (66141103721585758993809318271324801995252443398005120933835238960292083844579967203840484113523119811420749791767446825 : Int) * 1370978464907977560113521 * 116583334277274442149964258614475039909000877753240933523910951515288221262539257464541650180219873 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH1) = N3.frac (66141103721585758993809318271324801995252443398005120933835238960292083844579967203840484113523119811420749791767446825) (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 + (66141103721585758993809318271324801995252443398005120933835238960292083844579967203840484113523119811420749791767446825 : Int) * 1) * (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) = (53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436 : Int) * 1 * 53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH1)) = N3.frac (53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436) (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436 : Int) * 53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 = (53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436 : Int) * 53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F04LogY ^ 2) * q11EdgeS005G003082F04LogH1)) = q11EdgeS005G003082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 0 5 q11EdgeS005G003082F04LogH1 q11EdgeS005G003082F04LogH0 q11EdgeS005G003082F04LogH1_exact hBridge32
theorem q11EdgeS005G003082F04LogP0_exact : (q11EdgeS005G003082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F04LogP0 := by
  have hBridge1 : q11EdgeS005G003082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082F04LogP1_exact : (q11EdgeS005G003082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F04LogP1 := by
  have hBridge1 : q11EdgeS005G003082F04LogP1 = N3.frac (5094571660017043194225) (1370978464907977560113521) := by simp only [q11EdgeS005G003082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge10 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5094571660017043194225 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1 * 1370978464907977560113521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogP0 * (q11EdgeS005G003082F04LogY ^ 2)) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5094571660017043194225 : Int) * 1370978464907977560113521 = (5094571660017043194225 : Int) * 1370978464907977560113521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F04LogP0 * (q11EdgeS005G003082F04LogY ^ 2)) = q11EdgeS005G003082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 0 q11EdgeS005G003082F04LogP0 q11EdgeS005G003082F04LogP1 q11EdgeS005G003082F04LogP0_exact hBridge19
theorem q11EdgeS005G003082F04LogP2_exact : (q11EdgeS005G003082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F04LogP2 := by
  have hBridge1 : q11EdgeS005G003082F04LogP2 = N3.frac (25954660399048811148589411797469391073350625) (1879581951241434658246228622093190641190407017441) := by simp only [q11EdgeS005G003082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F04LogP1 = N3.frac (5094571660017043194225) (1370978464907977560113521) := by simp only [q11EdgeS005G003082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge10 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge9.trans hBridge8
  have hInt11 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1879581951241434658246228622093190641190407017441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5094571660017043194225 : Int) * (5094571660017043194225 : Int) * (1879581951241434658246228622093190641190407017441 : Int) = (25954660399048811148589411797469391073350625 : Int) * 1370978464907977560113521 * 1370978464907977560113521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogP1 * (q11EdgeS005G003082F04LogY ^ 2)) = N3.frac (25954660399048811148589411797469391073350625) (1879581951241434658246228622093190641190407017441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1879581951241434658246228622093190641190407017441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1879581951241434658246228622093190641190407017441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25954660399048811148589411797469391073350625 : Int) * 1879581951241434658246228622093190641190407017441 = (25954660399048811148589411797469391073350625 : Int) * 1879581951241434658246228622093190641190407017441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F04LogP1 * (q11EdgeS005G003082F04LogY ^ 2)) = q11EdgeS005G003082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 1 q11EdgeS005G003082F04LogP1 q11EdgeS005G003082F04LogP2 q11EdgeS005G003082F04LogP1_exact hBridge19
theorem q11EdgeS005G003082F04LogP3_exact : (q11EdgeS005G003082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F04LogP3 := by
  have hBridge1 : q11EdgeS005G003082F04LogP3 = N3.frac (132227877314360714552520571213117974159791852563843095923400140625) (2576866378181723215040388284690882417447506794717625744505532818986919761) := by simp only [q11EdgeS005G003082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F04LogP2 = N3.frac (25954660399048811148589411797469391073350625) (1879581951241434658246228622093190641190407017441) := by simp only [q11EdgeS005G003082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge10 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge9.trans hBridge8
  have hInt11 : (1879581951241434658246228622093190641190407017441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2576866378181723215040388284690882417447506794717625744505532818986919761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25954660399048811148589411797469391073350625 : Int) * (5094571660017043194225 : Int) * (2576866378181723215040388284690882417447506794717625744505532818986919761 : Int) = (132227877314360714552520571213117974159791852563843095923400140625 : Int) * 1879581951241434658246228622093190641190407017441 * 1370978464907977560113521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogP2 * (q11EdgeS005G003082F04LogY ^ 2)) = N3.frac (132227877314360714552520571213117974159791852563843095923400140625) (2576866378181723215040388284690882417447506794717625744505532818986919761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2576866378181723215040388284690882417447506794717625744505532818986919761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2576866378181723215040388284690882417447506794717625744505532818986919761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132227877314360714552520571213117974159791852563843095923400140625 : Int) * 2576866378181723215040388284690882417447506794717625744505532818986919761 = (132227877314360714552520571213117974159791852563843095923400140625 : Int) * 2576866378181723215040388284690882417447506794717625744505532818986919761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F04LogP2 * (q11EdgeS005G003082F04LogY ^ 2)) = q11EdgeS005G003082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 2 q11EdgeS005G003082F04LogP2 q11EdgeS005G003082F04LogP3 q11EdgeS005G003082F04LogP2_exact hBridge19
theorem q11EdgeS005G003082F04LogP4_exact : (q11EdgeS005G003082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F04LogP4 := by
  have hBridge1 : q11EdgeS005G003082F04LogP4 = N3.frac (673644396429952592771649004709191043449580997072097240906834029364387501819064187890625) (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481) := by simp only [q11EdgeS005G003082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F04LogP3 = N3.frac (132227877314360714552520571213117974159791852563843095923400140625) (2576866378181723215040388284690882417447506794717625744505532818986919761) := by simp only [q11EdgeS005G003082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge10 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge9.trans hBridge8
  have hInt11 : (2576866378181723215040388284690882417447506794717625744505532818986919761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132227877314360714552520571213117974159791852563843095923400140625 : Int) * (5094571660017043194225 : Int) * (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 : Int) = (673644396429952592771649004709191043449580997072097240906834029364387501819064187890625 : Int) * 2576866378181723215040388284690882417447506794717625744505532818986919761 * 1370978464907977560113521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogP3 * (q11EdgeS005G003082F04LogY ^ 2)) = N3.frac (673644396429952592771649004709191043449580997072097240906834029364387501819064187890625) (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (673644396429952592771649004709191043449580997072097240906834029364387501819064187890625 : Int) * 3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 = (673644396429952592771649004709191043449580997072097240906834029364387501819064187890625 : Int) * 3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F04LogP3 * (q11EdgeS005G003082F04LogY ^ 2)) = q11EdgeS005G003082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 3 q11EdgeS005G003082F04LogP3 q11EdgeS005G003082F04LogP4 q11EdgeS005G003082F04LogP3_exact hBridge19
theorem q11EdgeS005G003082F04LogP5_exact : (q11EdgeS005G003082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F04LogP5 := by
  have hBridge1 : q11EdgeS005G003082F04LogP5 = N3.frac (3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625) (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601) := by simp only [q11EdgeS005G003082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F04LogP4 = N3.frac (673644396429952592771649004709191043449580997072097240906834029364387501819064187890625) (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481) := by simp only [q11EdgeS005G003082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge10 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge9.trans hBridge8
  have hInt11 : (3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (673644396429952592771649004709191043449580997072097240906834029364387501819064187890625 : Int) * (5094571660017043194225 : Int) * (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 : Int) = (3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625 : Int) * 3532828311432558853029219958014395148757602356158816167391240955008733977652704771652777278188481 * 1370978464907977560113521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogP4 * (q11EdgeS005G003082F04LogY ^ 2)) = N3.frac (3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625) (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625 : Int) * 4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 = (3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625 : Int) * 4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F04LogP4 * (q11EdgeS005G003082F04LogY ^ 2)) = q11EdgeS005G003082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 4 q11EdgeS005G003082F04LogP4 q11EdgeS005G003082F04LogP5 q11EdgeS005G003082F04LogP4_exact hBridge19
theorem q11EdgeS005G003082F04LogP6_exact : (q11EdgeS005G003082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F04LogP6 := by
  have hBridge1 : q11EdgeS005G003082F04LogP6 = N3.frac (17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625) (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121) := by simp only [q11EdgeS005G003082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F04LogP5 = N3.frac (3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625) (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601) := by simp only [q11EdgeS005G003082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge10 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge9.trans hBridge8
  have hInt11 : (4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3431929650981322706564902449504800776544850669154191203216118255928278167517899468840158156449461814931640625 : Int) * (5094571660017043194225 : Int) * (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 : Int) = (17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625 : Int) * 4843431535191252006430106819828725210668692217467911699705855064781722713106236633457739230027702962528997127883594551601 * 1370978464907977560113521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F04LogP5 * (q11EdgeS005G003082F04LogY ^ 2)) = N3.frac (17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625) (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625 : Int) * 6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 = (17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625 : Int) * 6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F04LogP5 * (q11EdgeS005G003082F04LogY ^ 2)) = q11EdgeS005G003082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04LogY ^ 2) 5 q11EdgeS005G003082F04LogP5 q11EdgeS005G003082F04LogP6 q11EdgeS005G003082F04LogP5_exact hBridge19
def q11EdgeS005G003082F04LogPositive : QI := ⟨((3944833810225 : Rat) / 1099511627776), ((3944833810227 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082F04LogPositive_exact : logPos q11EdgeS005G003082F04LogArgument q11EdgeS005G003082F04LogK = q11EdgeS005G003082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082F04LogArgument q11EdgeS005G003082F04LogK q11EdgeS005G003082F04LogDown q11EdgeS005G003082F04LogUp q11EdgeS005G003082F04LogY q11EdgeS005G003082F04LogH0 q11EdgeS005G003082F04LogP6 q11EdgeS005G003082F04LogPositive
    q11EdgeS005G003082F04LogDown_exact q11EdgeS005G003082F04LogUp_exact q11EdgeS005G003082F04LogY_exact q11EdgeS005G003082F04LogH0_exact q11EdgeS005G003082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F04LogDown = N3.frac (621132082073) (549755813888) := by simp only [q11EdgeS005G003082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F04LogUp = N3.frac (1242264164147) (1099511627776) := by simp only [q11EdgeS005G003082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F04LogY = N3.frac (71376268185) (1170887895961) := by simp only [q11EdgeS005G003082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082F04LogH0 = N3.frac (53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436) (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611) := by simp only [q11EdgeS005G003082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F04LogP6 = N3.frac (17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625) (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121) := by simp only [q11EdgeS005G003082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (621132082073 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1170887895961 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1170887895961 ≤ (71376268185 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (71376268185 : Int) * (53343887990825357829724984336387302119350866835545033817698240951559241928013182935238972014418255707630389156511307514436 : Int) * (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 : Int) = (3807487655263751559953040046788904330099406349366084624416924045561242045769165409401082353564827106147733607291067024135389695018660 : Int) * 1170887895961 * 53277746887103772070731175018115977317355614392147028696764405712598949844168602968035131530304732587818968406719540067611 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0) = N3.frac (3807487655263751559953040046788904330099406349366084624416924045561242045769165409401082353564827106147733607291067024135389695018660) (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3807487655263751559953040046788904330099406349366084624416924045561242045769165409401082353564827106147733607291067024135389695018660 : Int) * (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 : Int) = (7614975310527503119906080093577808660198812698732169248833848091122484091538330818802164707129654212295467214582134048270779390037320 : Int) * 1 * 62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) = N3.frac (7614975310527503119906080093577808660198812698732169248833848091122484091538330818802164707129654212295467214582134048270779390037320) (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7774977029843935585427201798711614067905990120180897498050850862700583922753341048409959927894525552830635622056280355983415310833079292299704062759107828281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71376268185 : Int) * (17484211539061628893788259114647127385146477512709563388504153019010031692919777079160957460576741535542987279538288456269775390625 : Int) * (7774977029843935585427201798711614067905990120180897498050850862700583922753341048409959927894525552830635622056280355983415310833079292299704062759107828281 : Int) = (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625 : Int) * 1170887895961 * 6640240331003391769912304292654669252230037760180133393998186881134616503984759863010289041840028403079842521300087138584716148810443610652297121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) = N3.frac (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625) (7774977029843935585427201798711614067905990120180897498050850862700583922753341048409959927894525552830635622056280355983415310833079292299704062759107828281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1170887895961 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (71376268185 : Int) * (71376268185 : Int) * (1370978464907977560113521 : Int) = (5094571660017043194225 : Int) * 1170887895961 * 1170887895961 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) = N3.frac (5094571660017043194225) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082F04LogY ^ 2) = (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogY) := pow_two q11EdgeS005G003082F04LogY
  have hBridge38 : (q11EdgeS005G003082F04LogY ^ 2) = N3.frac (5094571660017043194225) (1370978464907977560113521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1370978464907977560113521 - (5094571660017043194225 : Int) * 1) * (1370978464907977560113521 : Int) = (1365883893247960516919296 : Int) * 1 * 1370978464907977560113521 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2)) = N3.frac (1365883893247960516919296) (1370978464907977560113521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7774977029843935585427201798711614067905990120180897498050850862700583922753341048409959927894525552830635622056280355983415310833079292299704062759107828281 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1370978464907977560113521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7746085126252886033557391225699553638852044281393469838242914570144578167575420682087046894829620046287786872736812903004042852488286668006280800856027693056 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1365883893247960516919296 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625 : Int) * 1370978464907977560113521 * (7746085126252886033557391225699553638852044281393469838242914570144578167575420682087046894829620046287786872736812903004042852488286668006280800856027693056 : Int) = (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625 : Int) * 7774977029843935585427201798711614067905990120180897498050850862700583922753341048409959927894525552830635622056280355983415310833079292299704062759107828281 * (1365883893247960516919296 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))) = N3.frac (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625) (7746085126252886033557391225699553638852044281393469838242914570144578167575420682087046894829620046287786872736812903004042852488286668006280800856027693056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (7746085126252886033557391225699553638852044281393469838242914570144578167575420682087046894829620046287786872736812903004042852488286668006280800856027693056 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625 : Int) * (3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 : Int) = (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625 : Int) * 1 * 7746085126252886033557391225699553638852044281393469838242914570144578167575420682087046894829620046287786872736812903004042852488286668006280800856027693056 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2)))) = N3.frac (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625) (3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G003082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G003082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G003082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1242264164147 : Int) * 549755813888 - (621132082073 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082F04LogUp - q11EdgeS005G003082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1242264164146 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (621132082073 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1242264164146 : Int) = (1 : Int) * 1099511627776 * (621132082073 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082F04LogUp - q11EdgeS005G003082F04LogDown) / q11EdgeS005G003082F04LogDown) = N3.frac (1) (1242264164146) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7614975310527503119906080093577808660198812698732169248833848091122484091538330818802164707129654212295467214582134048270779390037320 : Int) * 3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 - (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625 : Int) * 62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171) * (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) = (5200586062065187802121029392049338469697470100515716770891176538628462718321134940900096091905263372472977622124811150122926027394776325488393867705951641485 : Int) * 62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 * 3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) = N3.frac (5200586062065187802121029392049338469697470100515716770891176538628462718321134940900096091905263372472977622124811150122926027394776325488393867705951641485) (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5200586062065187802121029392049338469697470100515716770891176538628462718321134940900096091905263372472977622124811150122926027394776325488393867705951641485 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808) * (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 : Int) = (14577193772044360783762465809325900045947213690367497437283348471396999419302979514034524469112632158157419342608604472759512684140883900876115687855136653269828948620650493 : Int) * 42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) + ((q11EdgeS005G003082F04LogK : Rat) * L2.lo)) = N3.frac (14577193772044360783762465809325900045947213690367497437283348471396999419302979514034524469112632158157419342608604472759512684140883900876115687855136653269828948620650493) (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7614975310527503119906080093577808660198812698732169248833848091122484091538330818802164707129654212295467214582134048270779390037320 : Int) * 3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 + (1247957771815334427165975663171324025882072764455229542432129771871137425319191574492608474487502068614344969660368439830601132990963134765625 : Int) * 62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171) * (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) = (5200586062065215257192009329406736121162059869644286176491994553678396225176116105923453114119902209859416347170320665712258555500452598713319668894916485235 : Int) * 62382268954183653084964941587811062739395716504031484392112362893341553252056744354579434895848398448912102575709374763990679473819171 * 3873042563126443016778695612849776819426022140696734919121457285072289083787710341043523447414810023143893436368406451502021426244143334003140400428013846528 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) = N3.frac (5200586062065215257192009329406736121162059869644286176491994553678396225176116105923453114119902209859416347170320665712258555500452598713319668894916485235) (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1242264164146 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5200586062065215257192009329406736121162059869644286176491994553678396225176116105923453114119902209859416347170320665712258555500452598713319668894916485235 : Int) * 1242264164146 + (1 : Int) * 42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808) * (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) = (5200586062099510272233096678191086064640613319460952899459969296413558726166091902067507662822513576350530591971863655451941003962781902622295262835758932083 : Int) * 42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 * 1242264164146 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) + ((q11EdgeS005G003082F04LogUp - q11EdgeS005G003082F04LogDown) / q11EdgeS005G003082F04LogDown)) = N3.frac (5200586062099510272233096678191086064640613319460952899459969296413558726166091902067507662822513576350530591971863655451941003962781902622295262835758932083) (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5200586062099510272233096678191086064640613319460952899459969296413558726166091902067507662822513576350530591971863655451941003962781902622295262835758932083 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808) * (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 : Int) = (14577193772047634029604930697623334086099379244190203073654696277900621133742050893872169758583836369643753834286352872169944461672342558328366413942061699615365440207673347 : Int) * 42603468194390873184565651741347545013686243547664084110336030135795179921664813751478757921562910254582827800052470966522235688685576674034544404708152311808 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) + ((q11EdgeS005G003082F04LogUp - q11EdgeS005G003082F04LogDown) / q11EdgeS005G003082F04LogDown)) + ((q11EdgeS005G003082F04LogK : Rat) * L2.hi)) = N3.frac (14577193772047634029604930697623334086099379244190203073654696277900621133742050893872169758583836369643753834286352872169944461672342558328366413942061699615365440207673347) (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3944833810225 : Int) * 4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 ≤ (14577193772044360783762465809325900045947213690367497437283348471396999419302979514034524469112632158157419342608604472759512684140883900876115687855136653269828948620650493 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (14577193772044360783762465809325900045947213690367497437283348471396999419302979514034524469112632158157419342608604472759512684140883900876115687855136653269828948620650493 : Int) * 1099511627776 < ((3944833810225 : Int)+1) * 4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) + ((q11EdgeS005G003082F04LogK : Rat) * L2.lo))) = N3.frac (3944833810225) 1099511627776 := root129_rdn_cert (3944833810225 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3944833810227 : Int)-1) * 4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 < (14577193772047634029604930697623334086099379244190203073654696277900621133742050893872169758583836369643753834286352872169944461672342558328366413942061699615365440207673347 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (14577193772047634029604930697623334086099379244190203073654696277900621133742050893872169758583836369643753834286352872169944461672342558328366413942061699615365440207673347 : Int) * 1099511627776 ≤ (3944833810227 : Int) * 4062983340682112997490468191275362492912887911573799525292971623973386757055741667888522903591433549364359645848509880687926834934766452220396461935820800000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) + ((q11EdgeS005G003082F04LogUp - q11EdgeS005G003082F04LogDown) / q11EdgeS005G003082F04LogDown)) + ((q11EdgeS005G003082F04LogK : Rat) * L2.hi))) = N3.frac (3944833810227) 1099511627776 := root129_rup_cert (3944833810227 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082F04LogPositive.lo = N3.frac (3944833810225) (1099511627776) := by simp only [q11EdgeS005G003082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082F04LogPositive.hi = N3.frac (3944833810227) (1099511627776) := by simp only [q11EdgeS005G003082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3944833810225 : Int) * 1099511627776 = (3944833810225 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) + ((q11EdgeS005G003082F04LogK : Rat) * L2.lo))) = q11EdgeS005G003082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3944833810227 : Int) * 1099511627776 = (3944833810227 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F04LogY * q11EdgeS005G003082F04LogP6) / ((1 : Rat) - (q11EdgeS005G003082F04LogY ^ 2))))) + ((q11EdgeS005G003082F04LogUp - q11EdgeS005G003082F04LogDown) / q11EdgeS005G003082F04LogDown)) + ((q11EdgeS005G003082F04LogK : Rat) * L2.hi))) = q11EdgeS005G003082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082F04LogValue : QI := ⟨((3944833810225 : Rat) / 1099511627776), ((3944833810227 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082F04LogValue_exact : logI q11EdgeS005G003082F04LogArgument = q11EdgeS005G003082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082F04LogArgument q11EdgeS005G003082F04LogK q11EdgeS005G003082F04LogPositive q11EdgeS005G003082F04LogValue q11EdgeS005G003082F04LogK_exact q11EdgeS005G003082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F04LogArgument = N3.frac (2432677634951111335268127422550558468758402201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (2432677634951111335268127422550558468758402201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F04LogPositive.lo = N3.frac (3944833810225) (1099511627776) := by simp only [q11EdgeS005G003082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082F04LogPositive.hi = N3.frac (3944833810227) (1099511627776) := by simp only [q11EdgeS005G003082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082F04LogValue.lo = N3.frac (3944833810225) (1099511627776) := by simp only [q11EdgeS005G003082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082F04LogValue.hi = N3.frac (3944833810227) (1099511627776) := by simp only [q11EdgeS005G003082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3944833810225 : Int) * 1099511627776 = (3944833810225 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082F04LogPositive.lo = q11EdgeS005G003082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3944833810227 : Int) * 1099511627776 = (3944833810227 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082F04LogPositive.hi = q11EdgeS005G003082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082F04AtanMagnitude : Rat := ((48463383667898767310149 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082F04AtanReduced : Rat := ((9163955391050000000000 : Rat) / 48463383667898767310149)
def q11EdgeS005G003082F04AtanRatio : Rat := ((-11807562103698767310149 : Rat) / 203017490062645069240596)
def q11EdgeS005G003082F04AtanDown : Rat := ((-63947947661 : Rat) / 1099511627776)
def q11EdgeS005G003082F04AtanUp : Rat := ((-15986986915 : Rat) / 274877906944)
def q11EdgeS005G003082F04AtanIndex : Nat := 1
theorem q11EdgeS005G003082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082F04AtanArgument = q11EdgeS005G003082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082F04AtanArgument = N3.frac (48463383667898767310149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (48463383667898767310149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082F04AtanMagnitude = N3.frac (48463383667898767310149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (48463383667898767310149 : Int) * 9163955391050000000000 = (48463383667898767310149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F04AtanArgument = q11EdgeS005G003082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082F04AtanMagnitude = q11EdgeS005G003082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G003082F04AtanMagnitude = N3.frac (48463383667898767310149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9163955391050000000000 < (48463383667898767310149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9163955391050000000000 * (48463383667898767310149 : Int) = (9163955391050000000000 : Int) * 1 * (48463383667898767310149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G003082F04AtanMagnitude) = N3.frac (9163955391050000000000) (48463383667898767310149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G003082F04AtanReduced = N3.frac (9163955391050000000000) (48463383667898767310149) := by simp only [q11EdgeS005G003082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9163955391050000000000 : Int) * 48463383667898767310149 = (9163955391050000000000 : Int) * 48463383667898767310149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G003082F04AtanMagnitude) = q11EdgeS005G003082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G003082F04AtanIndex_exact : atIdx q11EdgeS005G003082F04AtanReduced = q11EdgeS005G003082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G003082F04AtanReduced = N3.frac (9163955391050000000000) (48463383667898767310149) := by simp only [q11EdgeS005G003082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (48463383667898767310149 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 48463383667898767310149 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (48463383667898767310149 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9163955391050000000000 : Int) * 8 < (3 : Int) * 48463383667898767310149 := by decide +kernel
  have hBridge25 : q11EdgeS005G003082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G003082F04AtanIndex]
theorem q11EdgeS005G003082F04AtanRatio_exact : (q11EdgeS005G003082F04AtanReduced - (q11EdgeS005G003082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082F04AtanReduced * ((q11EdgeS005G003082F04AtanIndex : Rat) / 4)) = q11EdgeS005G003082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G003082F04AtanReduced = N3.frac (9163955391050000000000) (48463383667898767310149) := by simp only [q11EdgeS005G003082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G003082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G003082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (193853534671595069240596 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9163955391050000000000 : Int) * 4 - (1 : Int) * 48463383667898767310149) * (193853534671595069240596 : Int) = (-11807562103698767310149 : Int) * 48463383667898767310149 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082F04AtanReduced - ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11807562103698767310149) (193853534671595069240596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9163955391050000000000 : Int) * (1 : Int) * (48463383667898767310149 : Int) = (2290988847762500000000 : Int) * 48463383667898767310149 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F04AtanReduced * ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2290988847762500000000) (48463383667898767310149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 48463383667898767310149 + (2290988847762500000000 : Int) * 1) * (48463383667898767310149 : Int) = (50754372515661267310149 : Int) * 1 * 48463383667898767310149 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082F04AtanReduced * ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (50754372515661267310149) (48463383667898767310149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (193853534671595069240596 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (48463383667898767310149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (203017490062645069240596 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50754372515661267310149 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-11807562103698767310149 : Int) * 48463383667898767310149 * (203017490062645069240596 : Int) = (-11807562103698767310149 : Int) * 193853534671595069240596 * (50754372515661267310149 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082F04AtanReduced - ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F04AtanReduced * ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11807562103698767310149) (203017490062645069240596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082F04AtanRatio = N3.frac (-11807562103698767310149) (203017490062645069240596) := by simp only [q11EdgeS005G003082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (203017490062645069240596 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (203017490062645069240596 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-11807562103698767310149 : Int) * 203017490062645069240596 = (-11807562103698767310149 : Int) * 203017490062645069240596 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082F04AtanReduced - ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F04AtanReduced * ((q11EdgeS005G003082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082F04AtanDown_exact : rdn q11EdgeS005G003082F04AtanRatio = q11EdgeS005G003082F04AtanDown := by
  have hBridge1 : q11EdgeS005G003082F04AtanRatio = N3.frac (-11807562103698767310149) (203017490062645069240596) := by simp only [q11EdgeS005G003082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (203017490062645069240596 : Nat) := by decide +kernel
  have hInt3 : (-63947947661 : Int) * 203017490062645069240596 ≤ (-11807562103698767310149 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11807562103698767310149 : Int) * 1099511627776 < ((-63947947661 : Int)+1) * 203017490062645069240596 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082F04AtanRatio) = N3.frac (-63947947661) 1099511627776 := root129_rdn_cert (-63947947661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63947947661 : Int) * 1099511627776 = (-63947947661 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082F04AtanRatio) = q11EdgeS005G003082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082F04AtanUp_exact : rup q11EdgeS005G003082F04AtanRatio = q11EdgeS005G003082F04AtanUp := by
  have hBridge1 : q11EdgeS005G003082F04AtanRatio = N3.frac (-11807562103698767310149) (203017490062645069240596) := by simp only [q11EdgeS005G003082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (203017490062645069240596 : Nat) := by decide +kernel
  have hInt3 : ((-63947947660 : Int)-1) * 203017490062645069240596 < (-11807562103698767310149 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11807562103698767310149 : Int) * 1099511627776 ≤ (-63947947660 : Int) * 203017490062645069240596 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082F04AtanRatio) = N3.frac (-63947947660) 1099511627776 := root129_rup_cert (-63947947660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F04AtanUp = N3.frac (-15986986915) (274877906944) := by simp only [q11EdgeS005G003082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63947947660 : Int) * 274877906944 = (-15986986915 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082F04AtanRatio) = q11EdgeS005G003082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082F04AtanH0 : Rat := ((8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G003082F04AtanH1 : Rat := ((2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G003082F04AtanH2 : Rat := ((1221474372030421272492852520619458787526796249965623507558568112483726393693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G003082F04AtanH3 : Rat := ((144309050054270630577766993065119497119916950090415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G003082F04AtanH4 : Rat := ((13261379955670434963429647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F04AtanP1 : Rat := ((4089340010053995370921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082F04AtanP2 : Rat := ((16722701717828410961326987198500896372388241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082F04AtanP3 : Rat := ((68384813210914399740932400372076400416621567729600496415413739961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082F04AtanP4 : Rat := ((279648752743461286900415123566462622264948389597026171790661290161349135400874035074081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082F04AtanP5 : Rat := ((1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082F04AtanP6 : Rat := ((4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082F04AtanH6_exact : hsum (-q11EdgeS005G003082F04AtanDown ^ 2) 6 0 = q11EdgeS005G003082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge8 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (-4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082F04AtanH5_exact : hsum (-q11EdgeS005G003082F04AtanDown ^ 2) 5 1 = q11EdgeS005G003082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge8 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (-4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4089340010053995370921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH6)) = q11EdgeS005G003082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F04AtanDown ^ 2) 5 0 q11EdgeS005G003082F04AtanH6 q11EdgeS005G003082F04AtanH5 q11EdgeS005G003082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ba49bc1a7a9116c : q11EdgeS005G003082F04AtanH4 = N3.frac (13261379955670434963429647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanH4_exact : hsum (-q11EdgeS005G003082F04AtanDown ^ 2) 4 2 = q11EdgeS005G003082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge8 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (-4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F04AtanH4 = N3.frac (13261379955670434963429647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ba49bc1a7a9116c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4089340010053995370921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4089340010053995370921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH5) = N3.frac (-4089340010053995370921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4089340010053995370921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261379955670434963429647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH5)) = N3.frac (13261379955670434963429647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261379955670434963429647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261379955670434963429647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH5)) = q11EdgeS005G003082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F04AtanDown ^ 2) 4 1 q11EdgeS005G003082F04AtanH5 q11EdgeS005G003082F04AtanH4 q11EdgeS005G003082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2d58da6d3628e89a : q11EdgeS005G003082F04AtanH3 = N3.frac (144309050054270630577766993065119497119916950090415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanH3_exact : hsum (-q11EdgeS005G003082F04AtanDown ^ 2) 3 3 = q11EdgeS005G003082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge8 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (-4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F04AtanH3 = N3.frac (144309050054270630577766993065119497119916950090415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d58da6d3628e89a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F04AtanH4 = N3.frac (13261379955670434963429647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ba49bc1a7a9116c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4089340010053995370921 : Int) * (13261379955670434963429647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-54230291641251189199686481970360260860053094887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH4) = N3.frac (-54230291641251189199686481970360260860053094887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-54230291641251189199686481970360260860053094887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144309050054270630577766993065119497119916950090415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH4)) = N3.frac (144309050054270630577766993065119497119916950090415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144309050054270630577766993065119497119916950090415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144309050054270630577766993065119497119916950090415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH4)) = q11EdgeS005G003082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F04AtanDown ^ 2) 3 2 q11EdgeS005G003082F04AtanH4 q11EdgeS005G003082F04AtanH3 q11EdgeS005G003082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a8af3bc978c6a68e : q11EdgeS005G003082F04AtanH2 = N3.frac (1221474372030421272492852520619458787526796249965623507558568112483726393693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanH2_exact : hsum (-q11EdgeS005G003082F04AtanDown ^ 2) 2 4 = q11EdgeS005G003082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge8 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (-4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F04AtanH2 = N3.frac (1221474372030421272492852520619458787526796249965623507558568112483726393693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8af3bc978c6a68e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F04AtanH3 = N3.frac (144309050054270630577766993065119497119916950090415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d58da6d3628e89a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4089340010053995370921 : Int) * (144309050054270630577766993065119497119916950090415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-590128772199813581674529479076748788330018113836086083940997002411822215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH3) = N3.frac (-590128772199813581674529479076748788330018113836086083940997002411822215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-590128772199813581674529479076748788330018113836086083940997002411822215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221474372030421272492852520619458787526796249965623507558568112483726393693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH3)) = N3.frac (1221474372030421272492852520619458787526796249965623507558568112483726393693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221474372030421272492852520619458787526796249965623507558568112483726393693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221474372030421272492852520619458787526796249965623507558568112483726393693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH3)) = q11EdgeS005G003082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F04AtanDown ^ 2) 2 3 q11EdgeS005G003082F04AtanH3 q11EdgeS005G003082F04AtanH2 q11EdgeS005G003082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d58ec6071b55b9f5 : q11EdgeS005G003082F04AtanH1 = N3.frac (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanH1_exact : hsum (-q11EdgeS005G003082F04AtanDown ^ 2) 1 5 = q11EdgeS005G003082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge8 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (-4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F04AtanH1 = N3.frac (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d58ec6071b55b9f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F04AtanH2 = N3.frac (1221474372030421272492852520619458787526796249965623507558568112483726393693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8af3bc978c6a68e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4089340010053995370921 : Int) * (1221474372030421272492852520619458787526796249965623507558568112483726393693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4995024020799580608548412396102643190551614330025167625799475675479544747986998214133731210001253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH2) = N3.frac (-4995024020799580608548412396102643190551614330025167625799475675479544747986998214133731210001253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4995024020799580608548412396102643190551614330025167625799475675479544747986998214133731210001253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH2)) = N3.frac (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH2)) = q11EdgeS005G003082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F04AtanDown ^ 2) 1 4 q11EdgeS005G003082F04AtanH2 q11EdgeS005G003082F04AtanH1 q11EdgeS005G003082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_07bbca0448d3e497 : q11EdgeS005G003082F04AtanH0 = N3.frac (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanH0_exact : hsum (-q11EdgeS005G003082F04AtanDown ^ 2) 0 6 = q11EdgeS005G003082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge8 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (-4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F04AtanH0 = N3.frac (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07bbca0448d3e497
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F04AtanH1 = N3.frac (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d58ec6071b55b9f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4089340010053995370921 : Int) * (2462070002467851564557701658229730049175572108991908781663033581359184238528652837062387479201744027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10068241368645524524703626375248444139936305586175627933402397916279394989036171762288563534046357299346944611727961238867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH1) = N3.frac (-10068241368645524524703626375248444139936305586175627933402397916279394989036171762288563534046357299346944611727961238867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10068241368645524524703626375248444139936305586175627933402397916279394989036171762288563534046357299346944611727961238867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH1)) = N3.frac (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F04AtanDown ^ 2)) * q11EdgeS005G003082F04AtanH1)) = q11EdgeS005G003082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F04AtanDown ^ 2) 0 5 q11EdgeS005G003082F04AtanH1 q11EdgeS005G003082F04AtanH0 q11EdgeS005G003082F04AtanH1_exact hBridge33
theorem q11EdgeS005G003082F04AtanP0_exact : (q11EdgeS005G003082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G003082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6ab520b832ed479c : q11EdgeS005G003082F04AtanP1 = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanP1_exact : (q11EdgeS005G003082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G003082F04AtanP1 = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ab520b832ed479c
  have hBridge2 : q11EdgeS005G003082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge10 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4089340010053995370921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F04AtanP0 * (q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4089340010053995370921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4089340010053995370921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F04AtanP0 * (q11EdgeS005G003082F04AtanDown ^ 2)) = q11EdgeS005G003082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04AtanDown ^ 2) 0 q11EdgeS005G003082F04AtanP0 q11EdgeS005G003082F04AtanP1 q11EdgeS005G003082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_160c0fd21b21b082 : q11EdgeS005G003082F04AtanP2 = N3.frac (16722701717828410961326987198500896372388241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanP2_exact : (q11EdgeS005G003082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G003082F04AtanP2 = N3.frac (16722701717828410961326987198500896372388241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_160c0fd21b21b082
  have hBridge2 : q11EdgeS005G003082F04AtanP1 = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ab520b832ed479c
  have hBridge3 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge10 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4089340010053995370921 : Int) * (4089340010053995370921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16722701717828410961326987198500896372388241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F04AtanP1 * (q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (16722701717828410961326987198500896372388241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16722701717828410961326987198500896372388241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16722701717828410961326987198500896372388241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F04AtanP1 * (q11EdgeS005G003082F04AtanDown ^ 2)) = q11EdgeS005G003082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04AtanDown ^ 2) 1 q11EdgeS005G003082F04AtanP1 q11EdgeS005G003082F04AtanP2 q11EdgeS005G003082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f5ba0c2c5d37598 : q11EdgeS005G003082F04AtanP3 = N3.frac (68384813210914399740932400372076400416621567729600496415413739961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanP3_exact : (q11EdgeS005G003082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G003082F04AtanP3 = N3.frac (68384813210914399740932400372076400416621567729600496415413739961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f5ba0c2c5d37598
  have hBridge2 : q11EdgeS005G003082F04AtanP2 = N3.frac (16722701717828410961326987198500896372388241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_160c0fd21b21b082
  have hBridge3 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge10 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16722701717828410961326987198500896372388241 : Int) * (4089340010053995370921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (68384813210914399740932400372076400416621567729600496415413739961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F04AtanP2 * (q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (68384813210914399740932400372076400416621567729600496415413739961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68384813210914399740932400372076400416621567729600496415413739961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (68384813210914399740932400372076400416621567729600496415413739961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F04AtanP2 * (q11EdgeS005G003082F04AtanDown ^ 2)) = q11EdgeS005G003082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04AtanDown ^ 2) 2 q11EdgeS005G003082F04AtanP2 q11EdgeS005G003082F04AtanP3 q11EdgeS005G003082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ffb3135180538b95 : q11EdgeS005G003082F04AtanP4 = N3.frac (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanP4_exact : (q11EdgeS005G003082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G003082F04AtanP4 = N3.frac (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffb3135180538b95
  have hBridge2 : q11EdgeS005G003082F04AtanP3 = N3.frac (68384813210914399740932400372076400416621567729600496415413739961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f5ba0c2c5d37598
  have hBridge3 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge10 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68384813210914399740932400372076400416621567729600496415413739961 : Int) * (4089340010053995370921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F04AtanP3 * (q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F04AtanP3 * (q11EdgeS005G003082F04AtanDown ^ 2)) = q11EdgeS005G003082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04AtanDown ^ 2) 3 q11EdgeS005G003082F04AtanP3 q11EdgeS005G003082F04AtanP4 q11EdgeS005G003082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47817b028e028453 : q11EdgeS005G003082F04AtanP5 = N3.frac (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanP5_exact : (q11EdgeS005G003082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G003082F04AtanP5 = N3.frac (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47817b028e028453
  have hBridge2 : q11EdgeS005G003082F04AtanP4 = N3.frac (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffb3135180538b95
  have hBridge3 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge10 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279648752743461286900415123566462622264948389597026171790661290161349135400874035074081 : Int) * (4089340010053995370921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F04AtanP4 * (q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F04AtanP4 * (q11EdgeS005G003082F04AtanDown ^ 2)) = q11EdgeS005G003082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04AtanDown ^ 2) 4 q11EdgeS005G003082F04AtanP4 q11EdgeS005G003082F04AtanP5 q11EdgeS005G003082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46911307065f77ac : q11EdgeS005G003082F04AtanP6 = N3.frac (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanP6_exact : (q11EdgeS005G003082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G003082F04AtanP6 = N3.frac (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46911307065f77ac
  have hBridge2 : q11EdgeS005G003082F04AtanP5 = N3.frac (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47817b028e028453
  have hBridge3 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63947947661 : Int) * (-63947947661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4089340010053995370921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F04AtanDown ^ 2) = (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanDown) := pow_two q11EdgeS005G003082F04AtanDown
  have hBridge10 : (q11EdgeS005G003082F04AtanDown ^ 2) = N3.frac (4089340010053995370921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1143578833355533244539934658953021408383419467849265102753897604079405798099840035102335592832232967308198601 : Int) * (4089340010053995370921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F04AtanP5 * (q11EdgeS005G003082F04AtanDown ^ 2)) = N3.frac (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F04AtanP5 * (q11EdgeS005G003082F04AtanDown ^ 2)) = q11EdgeS005G003082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F04AtanDown ^ 2) 5 q11EdgeS005G003082F04AtanP5 q11EdgeS005G003082F04AtanP6 q11EdgeS005G003082F04AtanP5_exact hBridge19
def q11EdgeS005G003082F04AtanSeries : QI := ⟨((-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633 : Rat) / (3465 * 2 ^ 520)), ((-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G003082F04AtanShifted : QI := ⟨((211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223 : Rat) / (330448150634765625 * 2 ^ 520)), ((211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G003082F04AtanPositive : QI := ⟨((1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279 : Rat) / (330448150634765625 * 2 ^ 520)), ((1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G003082F04AtanValue : QI := ⟨((1521627927233 : Rat) / 1099511627776), ((1521627927235 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00ea6bc21cee0c62 : q11EdgeS005G003082F04AtanSeries.lo = N3.frac (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b482dee794ad2f52 : q11EdgeS005G003082F04AtanSeries.hi = N3.frac (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanSeries_exact : atser q11EdgeS005G003082F04AtanRatio = q11EdgeS005G003082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082F04AtanRatio q11EdgeS005G003082F04AtanDown q11EdgeS005G003082F04AtanUp q11EdgeS005G003082F04AtanH0 q11EdgeS005G003082F04AtanP6 q11EdgeS005G003082F04AtanSeries
    q11EdgeS005G003082F04AtanDown_exact q11EdgeS005G003082F04AtanUp_exact q11EdgeS005G003082F04AtanH0_exact q11EdgeS005G003082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F04AtanDown = N3.frac (-63947947661) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F04AtanUp = N3.frac (-15986986915) (274877906944) := by simp only [q11EdgeS005G003082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F04AtanH0 = N3.frac (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07bbca0448d3e497
  have hBridge7 : q11EdgeS005G003082F04AtanP6 = N3.frac (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46911307065f77ac
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-63947947661 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-63947947661 : Int) * (8937427586202492738633056304615187700412494266567083844024832272497064615299318567629432585581631228626057546273842103308973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-571530151506454571397839237251998095811669131468894459803098661745945977795295923611732443825902057051182252909893740395780360315662153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanH0) = N3.frac (-571530151506454571397839237251998095811669131468894459803098661745945977795295923611732443825902057051182252909893740395780360315662153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G003082F04AtanDown) = N3.frac (63947947661) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-63947947661) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (63947947661 : Int) * (4676482677891652615066705308248975525596138674948224986941128159145511226906378548949464283902035761382835388089816660385328281521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (299051469523388523257079451075616358467691841809286983349763672009330430421296990395273468560956227720259842381346218565406785039007981472381 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G003082F04AtanDown) * q11EdgeS005G003082F04AtanP6) = N3.frac (299051469523388523257079451075616358467691841809286983349763672009330430421296990395273468560956227720259842381346218565406785039007981472381) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (299051469523388523257079451075616358467691841809286983349763672009330430421296990395273468560956227720259842381346218565406785039007981472381 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23003959194106809481313803928893566035976295523791306411520282462256186955484383876559497581612017516943064798565093735800521926077537036337 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G003082F04AtanDown) * q11EdgeS005G003082F04AtanP6) / (13 : Rat)) = N3.frac (23003959194106809481313803928893566035976295523791306411520282462256186955484383876559497581612017516943064798565093735800521926077537036337) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-571530151506454571397839237251998095811669131468894459803098661745945977795295923611732443825902057051182252909893740395780360315662153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (23003959194106809481313803928893566035976295523791306411520282462256186955484383876559497581612017516943064798565093735800521926077537036337 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanH0) - (((-q11EdgeS005G003082F04AtanDown) * q11EdgeS005G003082F04AtanP6) / (13 : Rat))) = N3.frac (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-571530151506454571397839237251998095811669131468894459803098661745945977795295923611732443825902057051182252909893740395780360315662153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (23003959194106809481313803928893566035976295523791306411520282462256186955484383876559497581612017516943064798565093735800521926077537036337 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-690937556844413702144816072302112273801658101585811658328084907558277742373484381820037503338327108265880461113186961972865393928803210257988233229058827649223 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanH0) + (((-q11EdgeS005G003082F04AtanDown) * q11EdgeS005G003082F04AtanP6) / (13 : Rat))) = N3.frac (-690937556844413702144816072302112273801658101585811658328084907558277742373484381820037503338327108265880461113186961972865393928803210257988233229058827649223) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-15986986915 : Int) * 1099511627776 - (-63947947661 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G003082F04AtanUp - q11EdgeS005G003082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-690937556844413702144816072302112273801658101585811658328084907558277742373484381820037503338327108265880461113186961972865393928803210257988233229058827649223 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanH0) + (((-q11EdgeS005G003082F04AtanDown) * q11EdgeS005G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F04AtanUp - q11EdgeS005G003082F04AtanDown)) = N3.frac (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G003082F04AtanSeries.lo = N3.frac (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ea6bc21cee0c62
  have hBridge53 : q11EdgeS005G003082F04AtanSeries.hi = N3.frac (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b482dee794ad2f52
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanH0) - (((-q11EdgeS005G003082F04AtanDown) * q11EdgeS005G003082F04AtanP6) / (13 : Rat))) = q11EdgeS005G003082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G003082F04AtanDown * q11EdgeS005G003082F04AtanH0) + (((-q11EdgeS005G003082F04AtanDown) * q11EdgeS005G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F04AtanUp - q11EdgeS005G003082F04AtanDown)) = q11EdgeS005G003082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4410a76cfe4a6556 : q11EdgeS005G003082F04AtanShifted.lo = N3.frac (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c269155460043174 : q11EdgeS005G003082F04AtanShifted.hi = N3.frac (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanShifted_exact : atanS q11EdgeS005G003082F04AtanReduced = q11EdgeS005G003082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082F04AtanReduced q11EdgeS005G003082F04AtanRatio q11EdgeS005G003082F04AtanIndex q11EdgeS005G003082F04AtanSeries q11EdgeS005G003082F04AtanShifted
    q11EdgeS005G003082F04AtanIndex_exact q11EdgeS005G003082F04AtanRatio_exact q11EdgeS005G003082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F04AtanSeries.lo = N3.frac (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ea6bc21cee0c62
  have hBridge9 : q11EdgeS005G003082F04AtanSeries.hi = N3.frac (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b482dee794ad2f52
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-690937556844413861562253287462301979306319328818224287643812887432031174209041845255413104845107372823198701684468354388304447984902799355605180946390489464633 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G003082F04AtanSeries.lo) = N3.frac (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-690937556833596843417971159220375039400424780336392765763750782520550763508382468745027015464610247618765461433118161656529719980470483022259499320472532189383 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G003082F04AtanSeries.hi) = N3.frac (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082F04AtanShifted.lo = N3.frac (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4410a76cfe4a6556
  have hBridge21 : q11EdgeS005G003082F04AtanShifted.hi = N3.frac (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c269155460043174
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G003082F04AtanSeries.lo) = q11EdgeS005G003082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G003082F04AtanSeries.hi) = q11EdgeS005G003082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed6e6567208ba07c : q11EdgeS005G003082F04AtanPositive.lo = N3.frac (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5b961093a9b5ce4 : q11EdgeS005G003082F04AtanPositive.hi = N3.frac (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F04AtanPositive_exact : atanP q11EdgeS005G003082F04AtanMagnitude = q11EdgeS005G003082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082F04AtanMagnitude q11EdgeS005G003082F04AtanReduced q11EdgeS005G003082F04AtanShifted q11EdgeS005G003082F04AtanPositive
    q11EdgeS005G003082F04AtanReduced_exact q11EdgeS005G003082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F04AtanMagnitude = N3.frac (48463383667898767310149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9163955391050000000000 < (48463383667898767310149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G003082F04AtanShifted.lo = N3.frac (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4410a76cfe4a6556
  have hBridge24 : q11EdgeS005G003082F04AtanShifted.hi = N3.frac (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c269155460043174
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (211969171043231500299858570844439130268712568498516115463597495027588930967984073502114392580884190306308730707545191954343717886727017096747178018121002675703768648063320041 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F04AtanShifted.hi) = N3.frac (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (211969171042199909059159884994841246799292437315783671713416230319405931934608219735056592620655269996761505765696233675232708315326966217607820516677428204605768216236851223 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F04AtanShifted.lo) = N3.frac (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G003082F04AtanPositive.lo = N3.frac (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed6e6567208ba07c
  have hBridge46 : q11EdgeS005G003082F04AtanPositive.hi = N3.frac (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5b961093a9b5ce4
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F04AtanShifted.hi) = q11EdgeS005G003082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F04AtanShifted.lo) = q11EdgeS005G003082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G003082F04AtanValue_exact : atanI q11EdgeS005G003082F04AtanArgument = q11EdgeS005G003082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082F04AtanArgument q11EdgeS005G003082F04AtanMagnitude q11EdgeS005G003082F04AtanPositive q11EdgeS005G003082F04AtanValue
    q11EdgeS005G003082F04AtanMagnitude_exact q11EdgeS005G003082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F04AtanArgument = N3.frac (48463383667898767310149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (48463383667898767310149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F04AtanPositive.lo = N3.frac (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed6e6567208ba07c
  have hBridge10 : q11EdgeS005G003082F04AtanPositive.hi = N3.frac (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5b961093a9b5ce4
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1521627927233 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 392021990201438337639449047815361571873789950913073665760982448248600438098359087585637412035246176432039772704793926909211462353273744823542384414024153851765938243453845504 rfl
  have hInt13 : (1569674904222960571236523631299053058725859186419324388989308837793381619353916053621624526472953298269589486676905046077212375610175451780722342903310916104564302100563296279 : Int) * 1099511627776 < ((1521627927233 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 742207855434574820320121182135401534369276518040848283794978010796709922355860645681415674955679614020742463345405637695482317039875543869435950395694630148234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS005G003082F04AtanPositive.lo) = N3.frac (1521627927233) 1099511627776 := root129_rdn_cert (1521627927233 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1521627927235 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 392038715060995196952175372946495592833099669600712176524109337157456829115609401677954744447765866275225325259642616495363681012625921242499985506111892708716702187957256191 rfl
  have hInt17 : (1569674904223992162482893466376831007985077168751810648270705434846334228135071709683908878235453317245471977053708633308587296361826500482885169301720237019127194206438359017 : Int) * 1099511627776 ≤ (1521627927235 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 742191130575017961007394857004267513409966799353209773031851121887853531338610331589098342543159924177556910790556948109330098380523367450478349303606891291283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS005G003082F04AtanPositive.hi) = N3.frac (1521627927235) 1099511627776 := root129_rup_cert (1521627927235 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082F04AtanValue.lo = N3.frac (1521627927233) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082F04AtanValue.hi = N3.frac (1521627927235) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1521627927233 : Int) * 1099511627776 = (1521627927233 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082F04AtanPositive.lo) = q11EdgeS005G003082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1521627927235 : Int) * 1099511627776 = (1521627927235 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082F04AtanPositive.hi) = q11EdgeS005G003082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082F04 : EV := ⟨⟨((6857209656945 : Rat) / 1099511627776), ((3428604828477 : Rat) / 549755813888)⟩, ⟨((3944833810225 : Rat) / 2199023255552), ((3944833810227 : Rat) / 2199023255552)⟩, ⟨((1521627927233 : Rat) / 1099511627776), ((1521627927235 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082F04AtU_exact : edge q11EdgeS005G003082F04U q11EdgeS005G003082Y = q11EdgeS005G003082F04 := by
  refine q11Edge082_exact q11EdgeS005G003082F04U q11EdgeS005G003082Y q11EdgeS005G003082F04LogArgument q11EdgeS005G003082F04AtanArgument q11EdgeS005G003082F04LogValue q11EdgeS005G003082F04AtanValue q11EdgeS005G003082F04
    q11EdgeS005G003082F04LogArgument_exact q11EdgeS005G003082F04AtanArgument_exact q11EdgeS005G003082F04LogValue_exact q11EdgeS005G003082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F04U = N3.frac (48463383667898767310149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (48463383667898767310149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082F04LogValue.lo = N3.frac (3944833810225) (1099511627776) := by simp only [q11EdgeS005G003082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082F04LogValue.hi = N3.frac (3944833810227) (1099511627776) := by simp only [q11EdgeS005G003082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3944833810225 : Int) * (2199023255552 : Int) = (3944833810225 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.lo) = N3.frac (3944833810225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3944833810227 : Int) * (2199023255552 : Int) = (3944833810227 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.hi) = N3.frac (3944833810227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082F04AtanValue.lo = N3.frac (1521627927233) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082F04AtanValue.hi = N3.frac (1521627927235) (1099511627776) := by simp only [q11EdgeS005G003082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3944833810225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1745810554673 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.lo) - (1 : Rat)) = N3.frac (1745810554673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (48463383667898767310149 : Int) * (1745810554673 : Int) * (18038069210705586023617538293760000 : Int) = (84607886722584756182144185912276277 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.lo) - (1 : Rat))) = N3.frac (84607886722584756182144185912276277) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (1521627927233 : Int) * (14092241570863739080951201792 : Int) = (21787703823342324155413515625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.lo) = N3.frac (21787703823342324155413515625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((84607886722584756182144185912276277 : Int) * 14092241570863739080951201792 + (21787703823342324155413515625 : Int) * 18038069210705586023617538293760000) * (18038069210705586023617538293760000 : Int) = (112496147616462931101073485912276277 : Int) * 18038069210705586023617538293760000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.lo)) = N3.frac (112496147616462931101073485912276277) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3944833810227 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1745810554675 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.hi) - (1 : Rat)) = N3.frac (1745810554675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (721522768428223440944701531750400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (48463383667898767310149 : Int) * (1745810554675 : Int) * (721522768428223440944701531750400 : Int) = (3384315468907267317979199337875863 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.hi) - (1 : Rat))) = N3.frac (3384315468907267317979199337875863) (721522768428223440944701531750400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (1521627927235 : Int) * (14092241570863739080951201792 : Int) = (21787703823370961516010546875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.hi) = N3.frac (21787703823370961516010546875) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (721522768428223440944701531750400 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (721522768428223440944701531750400 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3384315468907267317979199337875863 : Int) * 14092241570863739080951201792 + (21787703823370961516010546875 : Int) * 721522768428223440944701531750400) * (721522768428223440944701531750400 : Int) = (4499845904663860547598939337875863 : Int) * 721522768428223440944701531750400 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.hi)) = N3.frac (4499845904663860547598939337875863) (721522768428223440944701531750400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18038069210705586023617538293760000 : Nat) := by decide +kernel
  have hInt79 : (6857209656945 : Int) * 18038069210705586023617538293760000 ≤ (112496147616462931101073485912276277 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (112496147616462931101073485912276277 : Int) * 1099511627776 < ((6857209656945 : Int)+1) * 18038069210705586023617538293760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.lo))) = N3.frac (6857209656945) 1099511627776 := root129_rdn_cert (6857209656945 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (721522768428223440944701531750400 : Nat) := by decide +kernel
  have hInt83 : ((6857209656954 : Int)-1) * 721522768428223440944701531750400 < (4499845904663860547598939337875863 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4499845904663860547598939337875863 : Int) * 1099511627776 ≤ (6857209656954 : Int) * 721522768428223440944701531750400 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.hi))) = N3.frac (6857209656954) 1099511627776 := root129_rup_cert (6857209656954 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082F04.g.lo = N3.frac (6857209656945) (1099511627776) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6857209656945 : Int) * 1099511627776 = (6857209656945 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.lo))) = q11EdgeS005G003082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082F04.g.hi = N3.frac (3428604828477) (549755813888) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6857209656954 : Int) * 549755813888 = (3428604828477 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F04AtanValue.hi))) = q11EdgeS005G003082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082F04.l.lo = N3.frac (3944833810225) (2199023255552) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3944833810225 : Int) * 2199023255552 = (3944833810225 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.lo) = q11EdgeS005G003082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082F04.l.hi = N3.frac (3944833810227) (2199023255552) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3944833810227 : Int) * 2199023255552 = (3944833810227 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F04LogValue.hi) = q11EdgeS005G003082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082F04.a.lo = N3.frac (1521627927233) (1099511627776) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1521627927233 : Int) * 1099511627776 = (1521627927233 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082F04AtanValue.lo = q11EdgeS005G003082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082F04.a.hi = N3.frac (1521627927235) (1099511627776) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1521627927235 : Int) * 1099511627776 = (1521627927235 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082F04AtanValue.hi = q11EdgeS005G003082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082F04_exact : edge (q11EdgeS005G003082X + frequencyEdge 4) q11EdgeS005G003082Y = q11EdgeS005G003082F04 := by
  rw [q11EdgeS005G003082F04U_exact]
  exact q11EdgeS005G003082F04AtU_exact

end Li2Lean.P0.Q11Data
end
