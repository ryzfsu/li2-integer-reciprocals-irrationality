/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G029.Coordinates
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

def q11EdgeS005G029082F02U : Rat := ((4841447020268665261 : Rat) / 1924364635402445000)
def q11EdgeS005G029082F02LogArgument : Rat := ((24619115260632582882626625462468198121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082F02AtanArgument : Rat := ((4841447020268665261 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082F02U_exact : q11EdgeS005G029082X + frequencyEdge 2 = q11EdgeS005G029082F02U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 2 + (5 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (4841447020268665261 : Int) * 1924364635402445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X + frequencyEdge 2) = N3.frac (4841447020268665261) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082F02U = N3.frac (4841447020268665261) (1924364635402445000) := by simp only [q11EdgeS005G029082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4841447020268665261 : Int) * 1924364635402445000 = (4841447020268665261 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X + frequencyEdge 2) = q11EdgeS005G029082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082F02LogArgument_exact : q11EdgeS005G029082F02U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082F02LogArgument := by
  have hBridge1 : q11EdgeS005G029082F02U = N3.frac (4841447020268665261) (1924364635402445000) := by simp only [q11EdgeS005G029082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4841447020268665261 : Int) * (4841447020268665261 : Int) * (3703179249987585076227111978025000000 : Int) = (23439609250068337654564125462468198121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02U * q11EdgeS005G029082F02U) = N3.frac (23439609250068337654564125462468198121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02U ^ 2) = (q11EdgeS005G029082F02U * q11EdgeS005G029082F02U) := pow_two q11EdgeS005G029082F02U
  have hBridge8 : (q11EdgeS005G029082F02U ^ 2) = N3.frac (23439609250068337654564125462468198121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217210129650000 : Int) * (217210129650000 : Int) * (148127169999503403049084479121 : Int) = (47180240422569809122500000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge14 : (q11EdgeS005G029082Y * q11EdgeS005G029082Y) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G029082Y ^ 2) = (q11EdgeS005G029082Y * q11EdgeS005G029082Y) := pow_two q11EdgeS005G029082Y
  have hBridge16 : (q11EdgeS005G029082Y ^ 2) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := hBridge15.trans hBridge14
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((23439609250068337654564125462468198121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (24619115260632582882626625462468198121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082F02U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (24619115260632582882626625462468198121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082F02LogArgument = N3.frac (24619115260632582882626625462468198121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24619115260632582882626625462468198121 : Int) * 3703179249987585076227111978025000000 = (24619115260632582882626625462468198121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082F02U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082F02AtanArgument_exact : q11EdgeS005G029082F02U / q11EdgeS005G029082Y = q11EdgeS005G029082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G029082F02U = N3.frac (4841447020268665261) (1924364635402445000) := by simp only [q11EdgeS005G029082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4841447020268665261 : Int) * 384872927080489 * (1086050648250000000 : Int) = (4841447020268665261 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F02U / q11EdgeS005G029082Y) = N3.frac (4841447020268665261) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082F02AtanArgument = N3.frac (4841447020268665261) (1086050648250000000) := by simp only [q11EdgeS005G029082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4841447020268665261 : Int) * 1086050648250000000 = (4841447020268665261 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F02U / q11EdgeS005G029082Y) = q11EdgeS005G029082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082F02LogK : Int := 3
def q11EdgeS005G029082F02LogDown : Rat := ((913708251319 : Rat) / 1099511627776)
def q11EdgeS005G029082F02LogUp : Rat := ((114213531415 : Rat) / 137438953472)
def q11EdgeS005G029082F02LogY : Rat := ((-185803376457 : Rat) / 2013219879095)
theorem q11EdgeS005G029082F02LogK_exact : logRed q11EdgeS005G029082F02LogArgument = q11EdgeS005G029082F02LogK := by
  have hBridge1 : q11EdgeS005G029082F02LogArgument = N3.frac (24619115260632582882626625462468198121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1645580183251908847369666484287831719 : Int) * 24619115260632582882626625462468198121 + (10939985743932716860359842537337414880 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082F02LogArgument.num = (24619115260632582882626625462468198121 : Int) ∧ q11EdgeS005G029082F02LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-1645580183251908847369666484287831719) (10939985743932716860359842537337414880) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 24619115260632582882626625462468198121 := by decide +kernel
  have hInt6 : (24619115260632582882626625462468198121 : Nat) < 2 ^ (124 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 24619115260632582882626625462468198121 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (29625433999900680609816895824200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24619115260632582882626625462468198121 : Int) * 1 * (29625433999900680609816895824200000000 : Int) = (24619115260632582882626625462468198121 : Int) * 3703179249987585076227111978025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F02LogArgument / pow2z (3 : Int)) = N3.frac (24619115260632582882626625462468198121) (29625433999900680609816895824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29625433999900680609816895824200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (24619115260632582882626625462468198121 : Int) * 3 ≤ (4 : Int) * 29625433999900680609816895824200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (29625433999900680609816895824200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 29625433999900680609816895824200000000 ≤ (24619115260632582882626625462468198121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 121 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24619115260632582882626625462468198121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G029082F02LogDown_exact : rdn (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK) = q11EdgeS005G029082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogArgument = N3.frac (24619115260632582882626625462468198121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (29625433999900680609816895824200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24619115260632582882626625462468198121 : Int) * 1 * (29625433999900680609816895824200000000 : Int) = (24619115260632582882626625462468198121 : Int) * 3703179249987585076227111978025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK) = N3.frac (24619115260632582882626625462468198121) (29625433999900680609816895824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29625433999900680609816895824200000000 : Nat) := by decide +kernel
  have hInt17 : (913708251319 : Int) * 29625433999900680609816895824200000000 ≤ (24619115260632582882626625462468198121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (24619115260632582882626625462468198121 : Int) * 1099511627776 < ((913708251319 : Int)+1) * 29625433999900680609816895824200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK)) = N3.frac (913708251319) 1099511627776 := root129_rdn_cert (913708251319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F02LogDown = N3.frac (913708251319) (1099511627776) := by simp only [q11EdgeS005G029082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (913708251319 : Int) * 1099511627776 = (913708251319 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK)) = q11EdgeS005G029082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F02LogUp_exact : rup (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK) = q11EdgeS005G029082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogArgument = N3.frac (24619115260632582882626625462468198121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (29625433999900680609816895824200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24619115260632582882626625462468198121 : Int) * 1 * (29625433999900680609816895824200000000 : Int) = (24619115260632582882626625462468198121 : Int) * 3703179249987585076227111978025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK) = N3.frac (24619115260632582882626625462468198121) (29625433999900680609816895824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29625433999900680609816895824200000000 : Nat) := by decide +kernel
  have hInt17 : ((913708251320 : Int)-1) * 29625433999900680609816895824200000000 < (24619115260632582882626625462468198121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (24619115260632582882626625462468198121 : Int) * 1099511627776 ≤ (913708251320 : Int) * 29625433999900680609816895824200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK)) = N3.frac (913708251320) 1099511627776 := root129_rup_cert (913708251320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F02LogUp = N3.frac (114213531415) (137438953472) := by simp only [q11EdgeS005G029082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (913708251320 : Int) * 137438953472 = (114213531415 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082F02LogArgument / pow2z q11EdgeS005G029082F02LogK)) = q11EdgeS005G029082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F02LogY_exact : logCoordinate q11EdgeS005G029082F02LogDown = q11EdgeS005G029082F02LogY := by
  have hBridge1 : q11EdgeS005G029082F02LogDown = N3.frac (913708251319) (1099511627776) := by simp only [q11EdgeS005G029082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((913708251319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-185803376457 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082F02LogDown - (1 : Rat)) = N3.frac (-185803376457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((913708251319 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2013219879095 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F02LogDown + (1 : Rat)) = N3.frac (2013219879095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-185803376457 : Int) * 1099511627776 * (2013219879095 : Int) = (-185803376457 : Int) * 1099511627776 * (2013219879095 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082F02LogDown - (1 : Rat)) / (q11EdgeS005G029082F02LogDown + (1 : Rat))) = N3.frac (-185803376457) (2013219879095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082F02LogDown = ((q11EdgeS005G029082F02LogDown - (1 : Rat)) / (q11EdgeS005G029082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082F02LogDown = N3.frac (-185803376457) (2013219879095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-185803376457 : Int) * 2013219879095 = (-185803376457 : Int) * 2013219879095 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082F02LogDown = q11EdgeS005G029082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082F02LogH0 : Rat := ((84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068 : Rat) / 84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125)
def q11EdgeS005G029082F02LogH1 : Rat := ((20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021 : Rat) / 62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375)
def q11EdgeS005G029082F02LogH2 : Rat := ((1031620085905608680078898834047409483923911606226414969783515744748338963168 : Rat) / 5126700958797042705662782954772579598373348657559190722453542474929269328125)
def q11EdgeS005G029082F02LogH3 : Rat := ((181905202337707329404015809161987648567032140352407 : Rat) / 1264898173728466969117776556116488637459805170198125)
def q11EdgeS005G029082F02LogH4 : Rat := ((44894303149741545555064916 : Rat) / 401252373876745355383883475)
def q11EdgeS005G029082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F02LogP1 : Rat := ((34522894702821661872849 : Rat) / 4053054281583286418019025)
def q11EdgeS005G029082F02LogP2 : Rat := ((1191830258662111961438703407725289726243376801 : Rat) / 16427249009460609988542552676837514772205261950625)
def q11EdgeS005G029082F02LogP3 : Rat := ((41145430523428796124133461191622200472048303337198879789491658376049 : Rat) / 66580531932429126047568609802241293485368164383885593798097954219860640625)
def q11EdgeS005G029082F02LogP4 : Rat := ((1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601 : Rat) / 269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625)
def q11EdgeS005G029082F02LogP5 : Rat := ((49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249 : Rat) / 1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625)
def q11EdgeS005G029082F02LogP6 : Rat := ((1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401 : Rat) / 4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625)
theorem q11EdgeS005G029082F02LogH6_exact : hsum (q11EdgeS005G029082F02LogY ^ 2) 6 0 = q11EdgeS005G029082F02LogH6 := by
  have hBridge1 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge8 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082F02LogH5_exact : hsum (q11EdgeS005G029082F02LogY ^ 2) 5 1 = q11EdgeS005G029082F02LogH5 := by
  have hBridge1 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge8 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34522894702821661872849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4053054281583286418019025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH6)) = q11EdgeS005G029082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 5 0 q11EdgeS005G029082F02LogH6 q11EdgeS005G029082F02LogH5 q11EdgeS005G029082F02LogH6_exact hBridge32
theorem q11EdgeS005G029082F02LogH4_exact : hsum (q11EdgeS005G029082F02LogY ^ 2) 4 2 = q11EdgeS005G029082F02LogH4 := by
  have hBridge1 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge8 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogH4 = N3.frac (44894303149741545555064916) (401252373876745355383883475) := by simp only [q11EdgeS005G029082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44583597097416150598209275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34522894702821661872849 : Int) * (1 : Int) * (44583597097416150598209275 : Int) = (34522894702821661872849 : Int) * 4053054281583286418019025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH5) = N3.frac (34522894702821661872849) (44583597097416150598209275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44583597097416150598209275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (401252373876745355383883475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44583597097416150598209275 + (34522894702821661872849 : Int) * 9) * (401252373876745355383883475 : Int) = (44894303149741545555064916 : Int) * 9 * 44583597097416150598209275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH5)) = N3.frac (44894303149741545555064916) (401252373876745355383883475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401252373876745355383883475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (401252373876745355383883475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44894303149741545555064916 : Int) * 401252373876745355383883475 = (44894303149741545555064916 : Int) * 401252373876745355383883475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH5)) = q11EdgeS005G029082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 4 1 q11EdgeS005G029082F02LogH5 q11EdgeS005G029082F02LogH4 q11EdgeS005G029082F02LogH5_exact hBridge32
theorem q11EdgeS005G029082F02LogH3_exact : hsum (q11EdgeS005G029082F02LogY ^ 2) 3 3 = q11EdgeS005G029082F02LogH3 := by
  have hBridge1 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge8 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogH3 = N3.frac (181905202337707329404015809161987648567032140352407) (1264898173728466969117776556116488637459805170198125) := by simp only [q11EdgeS005G029082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F02LogH4 = N3.frac (44894303149741545555064916) (401252373876745355383883475) := by simp only [q11EdgeS005G029082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (401252373876745355383883475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180699739104066709873968079445212662494257881456875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34522894702821661872849 : Int) * (44894303149741545555064916 : Int) * (180699739104066709873968079445212662494257881456875 : Int) = (172209033377231361435389959539283724682036985076 : Int) * 4053054281583286418019025 * 401252373876745355383883475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH4) = N3.frac (172209033377231361435389959539283724682036985076) (180699739104066709873968079445212662494257881456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180699739104066709873968079445212662494257881456875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1264898173728466969117776556116488637459805170198125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180699739104066709873968079445212662494257881456875 + (172209033377231361435389959539283724682036985076 : Int) * 7) * (1264898173728466969117776556116488637459805170198125 : Int) = (181905202337707329404015809161987648567032140352407 : Int) * 7 * 180699739104066709873968079445212662494257881456875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH4)) = N3.frac (181905202337707329404015809161987648567032140352407) (1264898173728466969117776556116488637459805170198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1264898173728466969117776556116488637459805170198125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1264898173728466969117776556116488637459805170198125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181905202337707329404015809161987648567032140352407 : Int) * 1264898173728466969117776556116488637459805170198125 = (181905202337707329404015809161987648567032140352407 : Int) * 1264898173728466969117776556116488637459805170198125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH4)) = q11EdgeS005G029082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 3 2 q11EdgeS005G029082F02LogH4 q11EdgeS005G029082F02LogH3 q11EdgeS005G029082F02LogH4_exact hBridge32
theorem q11EdgeS005G029082F02LogH2_exact : hsum (q11EdgeS005G029082F02LogY ^ 2) 2 4 = q11EdgeS005G029082F02LogH2 := by
  have hBridge1 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge8 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogH2 = N3.frac (1031620085905608680078898834047409483923911606226414969783515744748338963168) (5126700958797042705662782954772579598373348657559190722453542474929269328125) := by simp only [q11EdgeS005G029082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F02LogH3 = N3.frac (181905202337707329404015809161987648567032140352407) (1264898173728466969117776556116488637459805170198125) := by simp only [q11EdgeS005G029082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1264898173728466969117776556116488637459805170198125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34522894702821661872849 : Int) * (181905202337707329404015809161987648567032140352407 : Int) * (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) = (6279894146200138946342243092893564249241874714576825292807249762485097543 : Int) * 4053054281583286418019025 * 1264898173728466969117776556116488637459805170198125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH3) = N3.frac (6279894146200138946342243092893564249241874714576825292807249762485097543) (5126700958797042705662782954772579598373348657559190722453542474929269328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5126700958797042705662782954772579598373348657559190722453542474929269328125 + (6279894146200138946342243092893564249241874714576825292807249762485097543 : Int) * 5) * (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) = (1031620085905608680078898834047409483923911606226414969783515744748338963168 : Int) * 5 * 5126700958797042705662782954772579598373348657559190722453542474929269328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH3)) = N3.frac (1031620085905608680078898834047409483923911606226414969783515744748338963168) (5126700958797042705662782954772579598373348657559190722453542474929269328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1031620085905608680078898834047409483923911606226414969783515744748338963168 : Int) * 5126700958797042705662782954772579598373348657559190722453542474929269328125 = (1031620085905608680078898834047409483923911606226414969783515744748338963168 : Int) * 5126700958797042705662782954772579598373348657559190722453542474929269328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH3)) = q11EdgeS005G029082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 2 3 q11EdgeS005G029082F02LogH3 q11EdgeS005G029082F02LogH2 q11EdgeS005G029082F02LogH3_exact hBridge32
theorem q11EdgeS005G029082F02LogH1_exact : hsum (q11EdgeS005G029082F02LogY ^ 2) 1 5 = q11EdgeS005G029082F02LogH1 := by
  have hBridge1 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge8 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogH1 = N3.frac (20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021) (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375) := by simp only [q11EdgeS005G029082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F02LogH2 = N3.frac (1031620085905608680078898834047409483923911606226414969783515744748338963168) (5126700958797042705662782954772579598373348657559190722453542474929269328125) := by simp only [q11EdgeS005G029082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5126700958797042705662782954772579598373348657559190722453542474929269328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20778797271449493586837793511735019845676349817095498460527675089316232787666051908469827255217578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34522894702821661872849 : Int) * (1031620085905608680078898834047409483923911606226414969783515744748338963168 : Int) * (20778797271449493586837793511735019845676349817095498460527675089316232787666051908469827255217578125 : Int) = (35614511599035165665434878196236228982450359085127937340578749724913388805770319564594497710225632 : Int) * 4053054281583286418019025 * 5126700958797042705662782954772579598373348657559190722453542474929269328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH2) = N3.frac (35614511599035165665434878196236228982450359085127937340578749724913388805770319564594497710225632) (20778797271449493586837793511735019845676349817095498460527675089316232787666051908469827255217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20778797271449493586837793511735019845676349817095498460527675089316232787666051908469827255217578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20778797271449493586837793511735019845676349817095498460527675089316232787666051908469827255217578125 + (35614511599035165665434878196236228982450359085127937340578749724913388805770319564594497710225632 : Int) * 3) * (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 : Int) = (20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021 : Int) * 3 * 20778797271449493586837793511735019845676349817095498460527675089316232787666051908469827255217578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH2)) = N3.frac (20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021) (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021 : Int) * 62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 = (20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021 : Int) * 62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH2)) = q11EdgeS005G029082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 1 4 q11EdgeS005G029082F02LogH2 q11EdgeS005G029082F02LogH1 q11EdgeS005G029082F02LogH2_exact hBridge32
theorem q11EdgeS005G029082F02LogH0_exact : hsum (q11EdgeS005G029082F02LogY ^ 2) 0 6 = q11EdgeS005G029082F02LogH0 := by
  have hBridge1 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge8 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F02LogH0 = N3.frac (84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068) (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125) := by simp only [q11EdgeS005G029082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F02LogH1 = N3.frac (20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021) (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375) := by simp only [q11EdgeS005G029082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34522894702821661872849 : Int) * (20885640806246599083834098146323728532623700894350882272549411338490972954083362867163610748348255021 : Int) * (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) = (240344259451668886252442106561342480392772077265194328002879911647675733817875595304026163095615981109138284131945309274943 : Int) * 4053054281583286418019025 * 62336391814348480760513380535205059537029049451286495381583025267948698362998155725409481765652734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH1) = N3.frac (240344259451668886252442106561342480392772077265194328002879911647675733817875595304026163095615981109138284131945309274943) (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 + (240344259451668886252442106561342480392772077265194328002879911647675733817875595304026163095615981109138284131945309274943 : Int) * 1) * (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) = (84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068 : Int) * 1 * 84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH1)) = N3.frac (84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068) (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068 : Int) * 84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 = (84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068 : Int) * 84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F02LogY ^ 2) * q11EdgeS005G029082F02LogH1)) = q11EdgeS005G029082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 0 5 q11EdgeS005G029082F02LogH1 q11EdgeS005G029082F02LogH0 q11EdgeS005G029082F02LogH1_exact hBridge32
theorem q11EdgeS005G029082F02LogP0_exact : (q11EdgeS005G029082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F02LogP0 := by
  have hBridge1 : q11EdgeS005G029082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082F02LogP1_exact : (q11EdgeS005G029082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F02LogP1 := by
  have hBridge1 : q11EdgeS005G029082F02LogP1 = N3.frac (34522894702821661872849) (4053054281583286418019025) := by simp only [q11EdgeS005G029082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge10 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (34522894702821661872849 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 1 * 4053054281583286418019025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogP0 * (q11EdgeS005G029082F02LogY ^ 2)) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34522894702821661872849 : Int) * 4053054281583286418019025 = (34522894702821661872849 : Int) * 4053054281583286418019025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F02LogP0 * (q11EdgeS005G029082F02LogY ^ 2)) = q11EdgeS005G029082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 0 q11EdgeS005G029082F02LogP0 q11EdgeS005G029082F02LogP1 q11EdgeS005G029082F02LogP0_exact hBridge19
theorem q11EdgeS005G029082F02LogP2_exact : (q11EdgeS005G029082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F02LogP2 := by
  have hBridge1 : q11EdgeS005G029082F02LogP2 = N3.frac (1191830258662111961438703407725289726243376801) (16427249009460609988542552676837514772205261950625) := by simp only [q11EdgeS005G029082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F02LogP1 = N3.frac (34522894702821661872849) (4053054281583286418019025) := by simp only [q11EdgeS005G029082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge10 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge9.trans hBridge8
  have hInt11 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16427249009460609988542552676837514772205261950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34522894702821661872849 : Int) * (34522894702821661872849 : Int) * (16427249009460609988542552676837514772205261950625 : Int) = (1191830258662111961438703407725289726243376801 : Int) * 4053054281583286418019025 * 4053054281583286418019025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogP1 * (q11EdgeS005G029082F02LogY ^ 2)) = N3.frac (1191830258662111961438703407725289726243376801) (16427249009460609988542552676837514772205261950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16427249009460609988542552676837514772205261950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16427249009460609988542552676837514772205261950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1191830258662111961438703407725289726243376801 : Int) * 16427249009460609988542552676837514772205261950625 = (1191830258662111961438703407725289726243376801 : Int) * 16427249009460609988542552676837514772205261950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F02LogP1 * (q11EdgeS005G029082F02LogY ^ 2)) = q11EdgeS005G029082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 1 q11EdgeS005G029082F02LogP1 q11EdgeS005G029082F02LogP2 q11EdgeS005G029082F02LogP1_exact hBridge19
theorem q11EdgeS005G029082F02LogP3_exact : (q11EdgeS005G029082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F02LogP3 := by
  have hBridge1 : q11EdgeS005G029082F02LogP3 = N3.frac (41145430523428796124133461191622200472048303337198879789491658376049) (66580531932429126047568609802241293485368164383885593798097954219860640625) := by simp only [q11EdgeS005G029082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F02LogP2 = N3.frac (1191830258662111961438703407725289726243376801) (16427249009460609988542552676837514772205261950625) := by simp only [q11EdgeS005G029082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge10 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge9.trans hBridge8
  have hInt11 : (16427249009460609988542552676837514772205261950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66580531932429126047568609802241293485368164383885593798097954219860640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1191830258662111961438703407725289726243376801 : Int) * (34522894702821661872849 : Int) * (66580531932429126047568609802241293485368164383885593798097954219860640625 : Int) = (41145430523428796124133461191622200472048303337198879789491658376049 : Int) * 16427249009460609988542552676837514772205261950625 * 4053054281583286418019025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogP2 * (q11EdgeS005G029082F02LogY ^ 2)) = N3.frac (41145430523428796124133461191622200472048303337198879789491658376049) (66580531932429126047568609802241293485368164383885593798097954219860640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66580531932429126047568609802241293485368164383885593798097954219860640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66580531932429126047568609802241293485368164383885593798097954219860640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41145430523428796124133461191622200472048303337198879789491658376049 : Int) * 66580531932429126047568609802241293485368164383885593798097954219860640625 = (41145430523428796124133461191622200472048303337198879789491658376049 : Int) * 66580531932429126047568609802241293485368164383885593798097954219860640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F02LogP2 * (q11EdgeS005G029082F02LogY ^ 2)) = q11EdgeS005G029082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 2 q11EdgeS005G029082F02LogP2 q11EdgeS005G029082F02LogP3 q11EdgeS005G029082F02LogP2_exact hBridge19
theorem q11EdgeS005G029082F02LogP4_exact : (q11EdgeS005G029082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F02LogP4 := by
  have hBridge1 : q11EdgeS005G029082F02LogP4 = N3.frac (1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601) (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625) := by simp only [q11EdgeS005G029082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F02LogP3 = N3.frac (41145430523428796124133461191622200472048303337198879789491658376049) (66580531932429126047568609802241293485368164383885593798097954219860640625) := by simp only [q11EdgeS005G029082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge10 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge9.trans hBridge8
  have hInt11 : (66580531932429126047568609802241293485368164383885593798097954219860640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41145430523428796124133461191622200472048303337198879789491658376049 : Int) * (34522894702821661872849 : Int) * (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 : Int) = (1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601 : Int) * 66580531932429126047568609802241293485368164383885593798097954219860640625 * 4053054281583286418019025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogP3 * (q11EdgeS005G029082F02LogY ^ 2)) = N3.frac (1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601) (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601 : Int) * 269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 = (1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601 : Int) * 269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F02LogP3 * (q11EdgeS005G029082F02LogY ^ 2)) = q11EdgeS005G029082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 3 q11EdgeS005G029082F02LogP3 q11EdgeS005G029082F02LogP4 q11EdgeS005G029082F02LogP3_exact hBridge19
theorem q11EdgeS005G029082F02LogP5_exact : (q11EdgeS005G029082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F02LogP5 := by
  have hBridge1 : q11EdgeS005G029082F02LogP5 = N3.frac (49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249) (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625) := by simp only [q11EdgeS005G029082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F02LogP4 = N3.frac (1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601) (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625) := by simp only [q11EdgeS005G029082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge10 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge9.trans hBridge8
  have hInt11 : (269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1420459365462596704091144116709629563471995226876181867400212136561114476683325319264993601 : Int) * (34522894702821661872849 : Int) * (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 : Int) = (49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249 : Int) * 269854510018824592036854461191363894099692854767474005980878897263847179060598076733374379937890625 * 4053054281583286418019025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogP4 * (q11EdgeS005G029082F02LogY ^ 2)) = N3.frac (49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249) (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249 : Int) * 1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 = (49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249 : Int) * 1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F02LogP4 * (q11EdgeS005G029082F02LogY ^ 2)) = q11EdgeS005G029082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 4 q11EdgeS005G029082F02LogP4 q11EdgeS005G029082F02LogP5 q11EdgeS005G029082F02LogP4_exact hBridge19
theorem q11EdgeS005G029082F02LogP6_exact : (q11EdgeS005G029082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F02LogP6 := by
  have hBridge1 : q11EdgeS005G029082F02LogP6 = N3.frac (1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401) (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625) := by simp only [q11EdgeS005G029082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F02LogP5 = N3.frac (49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249) (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625) := by simp only [q11EdgeS005G029082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge10 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge9.trans hBridge8
  have hInt11 : (1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49038369103502098837362720307015644264500718805928444917137122335960191949052979263454213745743217404321660639249 : Int) * (34522894702821661872849 : Int) * (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 : Int) = (1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401 : Int) * 1093734977236356873878210774618202091728722580248528657739781611116443617061936236318675075880115073302811357710349619140625 * 4053054281583286418019025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F02LogP5 * (q11EdgeS005G029082F02LogY ^ 2)) = N3.frac (1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401) (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401 : Int) * 4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 = (1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401 : Int) * 4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F02LogP5 * (q11EdgeS005G029082F02LogY ^ 2)) = q11EdgeS005G029082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02LogY ^ 2) 5 q11EdgeS005G029082F02LogP5 q11EdgeS005G029082F02LogP6 q11EdgeS005G029082F02LogP5_exact hBridge19
def q11EdgeS005G029082F02LogPositive : QI := ⟨((2082839485667 : Rat) / 1099511627776), ((2082839485669 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082F02LogPositive_exact : logPos q11EdgeS005G029082F02LogArgument q11EdgeS005G029082F02LogK = q11EdgeS005G029082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082F02LogArgument q11EdgeS005G029082F02LogK q11EdgeS005G029082F02LogDown q11EdgeS005G029082F02LogUp q11EdgeS005G029082F02LogY q11EdgeS005G029082F02LogH0 q11EdgeS005G029082F02LogP6 q11EdgeS005G029082F02LogPositive
    q11EdgeS005G029082F02LogDown_exact q11EdgeS005G029082F02LogUp_exact q11EdgeS005G029082F02LogY_exact q11EdgeS005G029082F02LogH0_exact q11EdgeS005G029082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F02LogDown = N3.frac (913708251319) (1099511627776) := by simp only [q11EdgeS005G029082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F02LogUp = N3.frac (114213531415) (137438953472) := by simp only [q11EdgeS005G029082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F02LogY = N3.frac (-185803376457) (2013219879095) := by simp only [q11EdgeS005G029082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082F02LogH0 = N3.frac (84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068) (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125) := by simp only [q11EdgeS005G029082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F02LogP6 = N3.frac (1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401) (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625) := by simp only [q11EdgeS005G029082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (913708251319 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2013219879095 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-185803376457 : Int) * 1 < (0 : Int) * 2013219879095 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082F02LogY) = N3.frac (185803376457) (2013219879095) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-185803376457) (2013219879095))
  have hInt18 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-185803376457 : Int) * (84457937506651148174874671752162903543504410756401900973966063967613834247586965791842007005864476625425612827828865983103068 : Int) * (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 : Int) = (-15692569957330083225707527104361427771083929308811702529456251539717096300705600348868001527177068757157232118099015112229900744635670076 : Int) * 2013219879095 * 84217593247199479288622229645601561063111638679136706645963184055966158513769090196537980842768860644316474543696920673828125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0) = N3.frac (-15692569957330083225707527104361427771083929308811702529456251539717096300705600348868001527177068757157232118099015112229900744635670076) (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15692569957330083225707527104361427771083929308811702529456251539717096300705600348868001527177068757157232118099015112229900744635670076 : Int) * (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 : Int) = (-31385139914660166451415054208722855542167858617623405058912503079434192601411200697736003054354137514314464236198030224459801489271340152 : Int) * 1 * 169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) = N3.frac (-31385139914660166451415054208722855542167858617623405058912503079434192601411200697736003054354137514314464236198030224459801489271340152) (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8924537755654922769482739507277777231110884328006865772556913387659771107457136636781046391602745099709083058693931059861643561856846627011584514753978271484375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (185803376457 : Int) * (1692946452958306055797313888194887957033444390480690882960917870714542997274771632829187740476027045027378581500445143506061139896850401 : Int) * (8924537755654922769482739507277777231110884328006865772556913387659771107457136636781046391602745099709083058693931059861643561856846627011584514753978271484375 : Int) = (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257 : Int) * 2013219879095 * 4432967232405214533650173700962651148905843120209330436547426420573192441391884028206944507785225069034541694556578337302802194222263796035400390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) = N3.frac (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257) (8924537755654922769482739507277777231110884328006865772556913387659771107457136636781046391602745099709083058693931059861643561856846627011584514753978271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2013219879095 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-185803376457 : Int) * (-185803376457 : Int) * (4053054281583286418019025 : Int) = (34522894702821661872849 : Int) * 2013219879095 * 2013219879095 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) = N3.frac (34522894702821661872849) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082F02LogY ^ 2) = (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogY) := pow_two q11EdgeS005G029082F02LogY
  have hBridge39 : (q11EdgeS005G029082F02LogY ^ 2) = N3.frac (34522894702821661872849) (4053054281583286418019025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4053054281583286418019025 - (34522894702821661872849 : Int) * 1) * (4053054281583286418019025 : Int) = (4018531386880464756146176 : Int) * 1 * 4053054281583286418019025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2)) = N3.frac (4018531386880464756146176) (4053054281583286418019025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8924537755654922769482739507277777231110884328006865772556913387659771107457136636781046391602745099709083058693931059861643561856846627011584514753978271484375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4053054281583286418019025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8848520792692000242023480468692500938576241799584893529904488380494431781594267846624574688026085324029666519650440551910023530764114075193329896652800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4018531386880464756146176 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257 : Int) * 4053054281583286418019025 * (8848520792692000242023480468692500938576241799584893529904488380494431781594267846624574688026085324029666519650440551910023530764114075193329896652800000000000 : Int) = (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257 : Int) * 8924537755654922769482739507277777231110884328006865772556913387659771107457136636781046391602745099709083058693931059861643561856846627011584514753978271484375 * (4018531386880464756146176 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))) = N3.frac (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257) (8848520792692000242023480468692500938576241799584893529904488380494431781594267846624574688026085324029666519650440551910023530764114075193329896652800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8848520792692000242023480468692500938576241799584893529904488380494431781594267846624574688026085324029666519650440551910023530764114075193329896652800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257 : Int) * (4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 : Int) = (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257 : Int) * 1 * 8848520792692000242023480468692500938576241799584893529904488380494431781594267846624574688026085324029666519650440551910023530764114075193329896652800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2)))) = N3.frac (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257) (4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G029082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G029082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G029082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G029082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((114213531415 : Int) * 1099511627776 - (913708251319 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082F02LogUp - q11EdgeS005G029082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (913708251319 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (913708251319 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (913708251319 : Int) = (1 : Int) * 1099511627776 * (913708251319 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082F02LogUp - q11EdgeS005G029082F02LogDown) / q11EdgeS005G029082F02LogDown) = N3.frac (1) (913708251319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (68133610103728401863580799608932257227037061856803680180264560529807124718275862419009225097800856995028432201308392249707181186883678378988640204226560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-31385139914660166451415054208722855542167858617623405058912503079434192601411200697736003054354137514314464236198030224459801489271340152 : Int) * 4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 - (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257 : Int) * 169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875) * (68133610103728401863580799608932257227037061856803680180264560529807124718275862419009225097800856995028432201308392249707181186883678378988640204226560000000000 : Int) = (-12612216982874519146630708340751128702014485642889316702716096443106093581050716444836365108970655190214919146983326747277295277661296813353735074694907494908433 : Int) * 169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 * 4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) = N3.frac (-12612216982874519146630708340751128702014485642889316702716096443106093581050716444836365108970655190214919146983326747277295277661296813353735074694907494908433) (68133610103728401863580799608932257227037061856803680180264560529807124718275862419009225097800856995028432201308392249707181186883678378988640204226560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68133610103728401863580799608932257227037061856803680180264560529807124718275862419009225097800856995028432201308392249707181186883678378988640204226560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12612216982874519146630708340751128702014485642889316702716096443106093581050716444836365108970655190214919146983326747277295277661296813353735074694907494908433 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 68133610103728401863580799608932257227037061856803680180264560529807124718275862419009225097800856995028432201308392249707181186883678378988640204226560000000000) * (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 : Int) = (6302130969308364977539108000633758437678863672444057302129113019917329042697267419613992354176315304821449468870990202460936157722383010152563199698125309201423273003347 : Int) * 68133610103728401863580799608932257227037061856803680180264560529807124718275862419009225097800856995028432201308392249707181186883678378988640204226560000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) + ((q11EdgeS005G029082F02LogK : Rat) * L2.lo)) = N3.frac (6302130969308364977539108000633758437678863672444057302129113019917329042697267419613992354176315304821449468870990202460936157722383010152563199698125309201423273003347) (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-31385139914660166451415054208722855542167858617623405058912503079434192601411200697736003054354137514314464236198030224459801489271340152 : Int) * 4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 + (314555167120554981410331159657669175263620709023858715316235149950633088107357518763266149721196469430935312450385864911934066837513037205614409257 : Int) * 169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875) * (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 : Int) = (-63061084914324154237416976236618452511485147161455985924390807973371767692161184728613292486963732964017531478624269698269116965110046220475698365744872855516587 : Int) * 169548532894798824140787001776247299462020872886098926052762484374973421356501812658222343579854551831381716679778159933288063743310546875 * 4424260396346000121011740234346250469288120899792446764952244190247215890797133923312287344013042662014833259825220275955011765382057037596664948326400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) = N3.frac (-63061084914324154237416976236618452511485147161455985924390807973371767692161184728613292486963732964017531478624269698269116965110046220475698365744872855516587) (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (913708251319 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-63061084914324154237416976236618452511485147161455985924390807973371767692161184728613292486963732964017531478624269698269116965110046220475698365744872855516587 : Int) * 913708251319 + (1 : Int) * 340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000) * (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 : Int) = (-63061084913951313070636590363628277549651738618327564526315841946918091024847919143668446026889859662937492635973378751897540695568398975407061111293672855516587 : Int) * 340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 * 913708251319 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) + ((q11EdgeS005G029082F02LogUp - q11EdgeS005G029082F02LogDown) / q11EdgeS005G029082F02LogDown)) = N3.frac (-63061084913951313070636590363628277549651738618327564526315841946918091024847919143668446026889859662937492635973378751897540695568398975407061111293672855516587) (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-63061084913951313070636590363628277549651738618327564526315841946918091024847919143668446026889859662937492635973378751897540695568398975407061111293672855516587 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000) * (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 : Int) = (6302130969312479066050230612857228086002832437973871783043861029648427012258884914618489291566330482794322920779293599330217038345016906393844664346407729071642097252013 : Int) * 340668050518642009317903998044661286135185309284018400901322802649035623591379312095046125489004284975142161006541961248535905934418391894943201021132800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) + ((q11EdgeS005G029082F02LogUp - q11EdgeS005G029082F02LogDown) / q11EdgeS005G029082F02LogDown)) + ((q11EdgeS005G029082F02LogK : Rat) * L2.hi)) = N3.frac (6302130969312479066050230612857228086002832437973871783043861029648427012258884914618489291566330482794322920779293599330217038345016906393844664346407729071642097252013) (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2082839485667 : Int) * 3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 ≤ (6302130969308364977539108000633758437678863672444057302129113019917329042697267419613992354176315304821449468870990202460936157722383010152563199698125309201423273003347 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6302130969308364977539108000633758437678863672444057302129113019917329042697267419613992354176315304821449468870990202460936157722383010152563199698125309201423273003347 : Int) * 1099511627776 < ((2082839485667 : Int)+1) * 3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) + ((q11EdgeS005G029082F02LogK : Rat) * L2.lo))) = N3.frac (2082839485667) 1099511627776 := root129_rdn_cert (2082839485667 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2082839485669 : Int)-1) * 3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 < (6302130969312479066050230612857228086002832437973871783043861029648427012258884914618489291566330482794322920779293599330217038345016906393844664346407729071642097252013 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (6302130969312479066050230612857228086002832437973871783043861029648427012258884914618489291566330482794322920779293599330217038345016906393844664346407729071642097252013 : Int) * 1099511627776 ≤ (2082839485669 : Int) * 3326836430846113372245156230904895372413919035976742196301980494619488511634563594678184819228557470460372666079511340317733456390804608349054697472000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) + ((q11EdgeS005G029082F02LogUp - q11EdgeS005G029082F02LogDown) / q11EdgeS005G029082F02LogDown)) + ((q11EdgeS005G029082F02LogK : Rat) * L2.hi))) = N3.frac (2082839485669) 1099511627776 := root129_rup_cert (2082839485669 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082F02LogPositive.lo = N3.frac (2082839485667) (1099511627776) := by simp only [q11EdgeS005G029082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082F02LogPositive.hi = N3.frac (2082839485669) (1099511627776) := by simp only [q11EdgeS005G029082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2082839485667 : Int) * 1099511627776 = (2082839485667 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) + ((q11EdgeS005G029082F02LogK : Rat) * L2.lo))) = q11EdgeS005G029082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2082839485669 : Int) * 1099511627776 = (2082839485669 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082F02LogY * q11EdgeS005G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F02LogY) * q11EdgeS005G029082F02LogP6) / ((1 : Rat) - (q11EdgeS005G029082F02LogY ^ 2))))) + ((q11EdgeS005G029082F02LogUp - q11EdgeS005G029082F02LogDown) / q11EdgeS005G029082F02LogDown)) + ((q11EdgeS005G029082F02LogK : Rat) * L2.hi))) = q11EdgeS005G029082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082F02LogValue : QI := ⟨((2082839485667 : Rat) / 1099511627776), ((2082839485669 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082F02LogValue_exact : logI q11EdgeS005G029082F02LogArgument = q11EdgeS005G029082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082F02LogArgument q11EdgeS005G029082F02LogK q11EdgeS005G029082F02LogPositive q11EdgeS005G029082F02LogValue q11EdgeS005G029082F02LogK_exact q11EdgeS005G029082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F02LogArgument = N3.frac (24619115260632582882626625462468198121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (24619115260632582882626625462468198121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F02LogPositive.lo = N3.frac (2082839485667) (1099511627776) := by simp only [q11EdgeS005G029082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082F02LogPositive.hi = N3.frac (2082839485669) (1099511627776) := by simp only [q11EdgeS005G029082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082F02LogValue.lo = N3.frac (2082839485667) (1099511627776) := by simp only [q11EdgeS005G029082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082F02LogValue.hi = N3.frac (2082839485669) (1099511627776) := by simp only [q11EdgeS005G029082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2082839485667 : Int) * 1099511627776 = (2082839485667 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082F02LogPositive.lo = q11EdgeS005G029082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2082839485669 : Int) * 1099511627776 = (2082839485669 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082F02LogPositive.hi = q11EdgeS005G029082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082F02AtanMagnitude : Rat := ((4841447020268665261 : Rat) / 1086050648250000000)
def q11EdgeS005G029082F02AtanReduced : Rat := ((1086050648250000000 : Rat) / 4841447020268665261)
def q11EdgeS005G029082F02AtanRatio : Rat := ((-497244427268665261 : Rat) / 20451838729324661044)
def q11EdgeS005G029082F02AtanDown : Rat := ((-26732365577 : Rat) / 1099511627776)
def q11EdgeS005G029082F02AtanUp : Rat := ((-3341545697 : Rat) / 137438953472)
def q11EdgeS005G029082F02AtanIndex : Nat := 1
theorem q11EdgeS005G029082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082F02AtanArgument = q11EdgeS005G029082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082F02AtanArgument = N3.frac (4841447020268665261) (1086050648250000000) := by simp only [q11EdgeS005G029082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1086050648250000000 ≤ (4841447020268665261 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G029082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082F02AtanMagnitude = N3.frac (4841447020268665261) (1086050648250000000) := by simp only [q11EdgeS005G029082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4841447020268665261 : Int) * 1086050648250000000 = (4841447020268665261 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F02AtanArgument = q11EdgeS005G029082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082F02AtanMagnitude = q11EdgeS005G029082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G029082F02AtanMagnitude = N3.frac (4841447020268665261) (1086050648250000000) := by simp only [q11EdgeS005G029082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1086050648250000000 < (4841447020268665261 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1086050648250000000 * (4841447020268665261 : Int) = (1086050648250000000 : Int) * 1 * (4841447020268665261 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082F02AtanMagnitude) = N3.frac (1086050648250000000) (4841447020268665261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082F02AtanReduced = N3.frac (1086050648250000000) (4841447020268665261) := by simp only [q11EdgeS005G029082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1086050648250000000 : Int) * 4841447020268665261 = (1086050648250000000 : Int) * 4841447020268665261 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082F02AtanMagnitude) = q11EdgeS005G029082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082F02AtanIndex_exact : atIdx q11EdgeS005G029082F02AtanReduced = q11EdgeS005G029082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G029082F02AtanReduced = N3.frac (1086050648250000000) (4841447020268665261) := by simp only [q11EdgeS005G029082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4841447020268665261 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4841447020268665261 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4841447020268665261 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1086050648250000000 : Int) * 8 < (3 : Int) * 4841447020268665261 := by decide +kernel
  have hBridge25 : q11EdgeS005G029082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G029082F02AtanIndex]
theorem q11EdgeS005G029082F02AtanRatio_exact : (q11EdgeS005G029082F02AtanReduced - (q11EdgeS005G029082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082F02AtanReduced * ((q11EdgeS005G029082F02AtanIndex : Rat) / 4)) = q11EdgeS005G029082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G029082F02AtanReduced = N3.frac (1086050648250000000) (4841447020268665261) := by simp only [q11EdgeS005G029082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G029082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G029082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19365788081074661044 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1086050648250000000 : Int) * 4 - (1 : Int) * 4841447020268665261) * (19365788081074661044 : Int) = (-497244427268665261 : Int) * 4841447020268665261 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082F02AtanReduced - ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-497244427268665261) (19365788081074661044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1086050648250000000 : Int) * (1 : Int) * (4841447020268665261 : Int) = (271512662062500000 : Int) * 4841447020268665261 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F02AtanReduced * ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (271512662062500000) (4841447020268665261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4841447020268665261 + (271512662062500000 : Int) * 1) * (4841447020268665261 : Int) = (5112959682331165261 : Int) * 1 * 4841447020268665261 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082F02AtanReduced * ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5112959682331165261) (4841447020268665261) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19365788081074661044 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4841447020268665261 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20451838729324661044 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5112959682331165261 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-497244427268665261 : Int) * 4841447020268665261 * (20451838729324661044 : Int) = (-497244427268665261 : Int) * 19365788081074661044 * (5112959682331165261 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082F02AtanReduced - ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F02AtanReduced * ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-497244427268665261) (20451838729324661044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082F02AtanRatio = N3.frac (-497244427268665261) (20451838729324661044) := by simp only [q11EdgeS005G029082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (20451838729324661044 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (20451838729324661044 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-497244427268665261 : Int) * 20451838729324661044 = (-497244427268665261 : Int) * 20451838729324661044 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082F02AtanReduced - ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F02AtanReduced * ((q11EdgeS005G029082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082F02AtanDown_exact : rdn q11EdgeS005G029082F02AtanRatio = q11EdgeS005G029082F02AtanDown := by
  have hBridge1 : q11EdgeS005G029082F02AtanRatio = N3.frac (-497244427268665261) (20451838729324661044) := by simp only [q11EdgeS005G029082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20451838729324661044 : Nat) := by decide +kernel
  have hInt3 : (-26732365577 : Int) * 20451838729324661044 ≤ (-497244427268665261 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-497244427268665261 : Int) * 1099511627776 < ((-26732365577 : Int)+1) * 20451838729324661044 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082F02AtanRatio) = N3.frac (-26732365577) 1099511627776 := root129_rdn_cert (-26732365577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26732365577 : Int) * 1099511627776 = (-26732365577 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082F02AtanRatio) = q11EdgeS005G029082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082F02AtanUp_exact : rup q11EdgeS005G029082F02AtanRatio = q11EdgeS005G029082F02AtanUp := by
  have hBridge1 : q11EdgeS005G029082F02AtanRatio = N3.frac (-497244427268665261) (20451838729324661044) := by simp only [q11EdgeS005G029082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20451838729324661044 : Nat) := by decide +kernel
  have hInt3 : ((-26732365576 : Int)-1) * 20451838729324661044 < (-497244427268665261 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-497244427268665261 : Int) * 1099511627776 ≤ (-26732365576 : Int) * 20451838729324661044 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082F02AtanRatio) = N3.frac (-26732365576) 1099511627776 := root129_rup_cert (-26732365576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F02AtanUp = N3.frac (-3341545697) (137438953472) := by simp only [q11EdgeS005G029082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26732365576 : Int) * 137438953472 = (-3341545697 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082F02AtanRatio) = q11EdgeS005G029082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082F02AtanH0 : Rat := ((8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G029082F02AtanH1 : Rat := ((2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G029082F02AtanH2 : Rat := ((1223908266863648002057272043112312201355238157342487036475912283811471671413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G029082F02AtanH3 : Rat := ((144622172289529306972364325292801647998779893322399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G029082F02AtanH4 : Rat := ((13291752441436839550881575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G029082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F02AtanP1 : Rat := ((714619369342374542929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G029082F02AtanP2 : Rat := ((510680843039293120776391111247841663899041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G029082F02AtanP3 : Rat := ((364942421987971812393439779430212312795060939640326002376431089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G029082F02AtanP4 : Rat := ((260794923447323137085920403719857184506142591648953822430595558013347202898640719681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G029082F02AtanP5 : Rat := ((186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G029082F02AtanP6 : Rat := ((133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G029082F02AtanH6_exact : hsum (-q11EdgeS005G029082F02AtanDown ^ 2) 6 0 = q11EdgeS005G029082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge8 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (-714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082F02AtanH5_exact : hsum (-q11EdgeS005G029082F02AtanDown ^ 2) 5 1 = q11EdgeS005G029082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge8 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (-714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-714619369342374542929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH6)) = q11EdgeS005G029082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F02AtanDown ^ 2) 5 0 q11EdgeS005G029082F02AtanH6 q11EdgeS005G029082F02AtanH5 q11EdgeS005G029082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66d548edfcf46b43 : q11EdgeS005G029082F02AtanH4 = N3.frac (13291752441436839550881575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanH4_exact : hsum (-q11EdgeS005G029082F02AtanDown ^ 2) 4 2 = q11EdgeS005G029082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge8 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (-714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F02AtanH4 = N3.frac (13291752441436839550881575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66d548edfcf46b43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-714619369342374542929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-714619369342374542929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH5) = N3.frac (-714619369342374542929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-714619369342374542929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291752441436839550881575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH5)) = N3.frac (13291752441436839550881575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291752441436839550881575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291752441436839550881575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH5)) = q11EdgeS005G029082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F02AtanDown ^ 2) 4 1 q11EdgeS005G029082F02AtanH5 q11EdgeS005G029082F02AtanH4 q11EdgeS005G029082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1ba05aa123924de3 : q11EdgeS005G029082F02AtanH3 = N3.frac (144622172289529306972364325292801647998779893322399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanH3_exact : hsum (-q11EdgeS005G029082F02AtanDown ^ 2) 3 3 = q11EdgeS005G029082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge8 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (-714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F02AtanH3 = N3.frac (144622172289529306972364325292801647998779893322399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ba05aa123924de3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F02AtanH4 = N3.frac (13291752441436839550881575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66d548edfcf46b43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-714619369342374542929 : Int) * (13291752441436839550881575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9498543747154561400067592301481563879632633175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH4) = N3.frac (-9498543747154561400067592301481563879632633175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9498543747154561400067592301481563879632633175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144622172289529306972364325292801647998779893322399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH4)) = N3.frac (144622172289529306972364325292801647998779893322399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144622172289529306972364325292801647998779893322399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144622172289529306972364325292801647998779893322399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH4)) = q11EdgeS005G029082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F02AtanDown ^ 2) 3 2 q11EdgeS005G029082F02AtanH4 q11EdgeS005G029082F02AtanH3 q11EdgeS005G029082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_89b3a39091e20ed7 : q11EdgeS005G029082F02AtanH2 = N3.frac (1223908266863648002057272043112312201355238157342487036475912283811471671413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanH2_exact : hsum (-q11EdgeS005G029082F02AtanDown ^ 2) 2 4 = q11EdgeS005G029082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge8 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (-714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F02AtanH2 = N3.frac (1223908266863648002057272043112312201355238157342487036475912283811471671413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89b3a39091e20ed7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F02AtanH3 = N3.frac (144622172289529306972364325292801647998779893322399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ba05aa123924de3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-714619369342374542929 : Int) * (144622172289529306972364325292801647998779893322399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-103349805554467668790624980506066022641636638463380300472162736862766671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH3) = N3.frac (-103349805554467668790624980506066022641636638463380300472162736862766671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-103349805554467668790624980506066022641636638463380300472162736862766671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223908266863648002057272043112312201355238157342487036475912283811471671413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH3)) = N3.frac (1223908266863648002057272043112312201355238157342487036475912283811471671413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223908266863648002057272043112312201355238157342487036475912283811471671413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223908266863648002057272043112312201355238157342487036475912283811471671413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH3)) = q11EdgeS005G029082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F02AtanDown ^ 2) 2 3 q11EdgeS005G029082F02AtanH3 q11EdgeS005G029082F02AtanH2 q11EdgeS005G029082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e53a8069e2796d67 : q11EdgeS005G029082F02AtanH1 = N3.frac (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanH1_exact : hsum (-q11EdgeS005G029082F02AtanDown ^ 2) 1 5 = q11EdgeS005G029082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge8 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (-714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F02AtanH1 = N3.frac (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e53a8069e2796d67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F02AtanH2 = N3.frac (1223908266863648002057272043112312201355238157342487036475912283811471671413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89b3a39091e20ed7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-714619369342374542929 : Int) * (1223908266863648002057272043112312201355238157342487036475912283811471671413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-874628553799018777722744490380163908904669109396160281377170604382251019874782537903857550588677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH2) = N3.frac (-874628553799018777722744490380163908904669109396160281377170604382251019874782537903857550588677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-874628553799018777722744490380163908904669109396160281377170604382251019874782537903857550588677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH2)) = N3.frac (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH2)) = q11EdgeS005G029082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F02AtanDown ^ 2) 1 4 q11EdgeS005G029082F02AtanH2 q11EdgeS005G029082F02AtanH1 q11EdgeS005G029082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b660e2c117020db : q11EdgeS005G029082F02AtanH0 = N3.frac (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanH0_exact : hsum (-q11EdgeS005G029082F02AtanDown ^ 2) 0 6 = q11EdgeS005G029082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge8 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (-714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F02AtanH0 = N3.frac (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b660e2c117020db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F02AtanH1 = N3.frac (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e53a8069e2796d67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-714619369342374542929 : Int) * (2466190397934852126388527326135452528457219054212537789007455886430281532256765052738617352861156603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1762387426850423739936911268933650077170604499389258285885610559388711400763380761000522159433614772139309909350415310187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH1) = N3.frac (-1762387426850423739936911268933650077170604499389258285885610559388711400763380761000522159433614772139309909350415310187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1762387426850423739936911268933650077170604499389258285885610559388711400763380761000522159433614772139309909350415310187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH1)) = N3.frac (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F02AtanDown ^ 2)) * q11EdgeS005G029082F02AtanH1)) = q11EdgeS005G029082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F02AtanDown ^ 2) 0 5 q11EdgeS005G029082F02AtanH1 q11EdgeS005G029082F02AtanH0 q11EdgeS005G029082F02AtanH1_exact hBridge33
theorem q11EdgeS005G029082F02AtanP0_exact : (q11EdgeS005G029082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G029082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6ffaa80cb9da5d8 : q11EdgeS005G029082F02AtanP1 = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanP1_exact : (q11EdgeS005G029082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G029082F02AtanP1 = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6ffaa80cb9da5d8
  have hBridge2 : q11EdgeS005G029082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge10 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (714619369342374542929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F02AtanP0 * (q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (714619369342374542929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (714619369342374542929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F02AtanP0 * (q11EdgeS005G029082F02AtanDown ^ 2)) = q11EdgeS005G029082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02AtanDown ^ 2) 0 q11EdgeS005G029082F02AtanP0 q11EdgeS005G029082F02AtanP1 q11EdgeS005G029082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b827ae476992370 : q11EdgeS005G029082F02AtanP2 = N3.frac (510680843039293120776391111247841663899041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanP2_exact : (q11EdgeS005G029082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G029082F02AtanP2 = N3.frac (510680843039293120776391111247841663899041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b827ae476992370
  have hBridge2 : q11EdgeS005G029082F02AtanP1 = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6ffaa80cb9da5d8
  have hBridge3 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge10 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (714619369342374542929 : Int) * (714619369342374542929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (510680843039293120776391111247841663899041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F02AtanP1 * (q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (510680843039293120776391111247841663899041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510680843039293120776391111247841663899041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (510680843039293120776391111247841663899041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F02AtanP1 * (q11EdgeS005G029082F02AtanDown ^ 2)) = q11EdgeS005G029082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02AtanDown ^ 2) 1 q11EdgeS005G029082F02AtanP1 q11EdgeS005G029082F02AtanP2 q11EdgeS005G029082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_767e8ead964dab18 : q11EdgeS005G029082F02AtanP3 = N3.frac (364942421987971812393439779430212312795060939640326002376431089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanP3_exact : (q11EdgeS005G029082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G029082F02AtanP3 = N3.frac (364942421987971812393439779430212312795060939640326002376431089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_767e8ead964dab18
  have hBridge2 : q11EdgeS005G029082F02AtanP2 = N3.frac (510680843039293120776391111247841663899041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b827ae476992370
  have hBridge3 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge10 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510680843039293120776391111247841663899041 : Int) * (714619369342374542929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (364942421987971812393439779430212312795060939640326002376431089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F02AtanP2 * (q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (364942421987971812393439779430212312795060939640326002376431089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364942421987971812393439779430212312795060939640326002376431089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (364942421987971812393439779430212312795060939640326002376431089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F02AtanP2 * (q11EdgeS005G029082F02AtanDown ^ 2)) = q11EdgeS005G029082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02AtanDown ^ 2) 2 q11EdgeS005G029082F02AtanP2 q11EdgeS005G029082F02AtanP3 q11EdgeS005G029082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_654fd1b2577684c7 : q11EdgeS005G029082F02AtanP4 = N3.frac (260794923447323137085920403719857184506142591648953822430595558013347202898640719681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanP4_exact : (q11EdgeS005G029082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G029082F02AtanP4 = N3.frac (260794923447323137085920403719857184506142591648953822430595558013347202898640719681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654fd1b2577684c7
  have hBridge2 : q11EdgeS005G029082F02AtanP3 = N3.frac (364942421987971812393439779430212312795060939640326002376431089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_767e8ead964dab18
  have hBridge3 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge10 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (364942421987971812393439779430212312795060939640326002376431089 : Int) * (714619369342374542929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (260794923447323137085920403719857184506142591648953822430595558013347202898640719681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F02AtanP3 * (q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (260794923447323137085920403719857184506142591648953822430595558013347202898640719681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260794923447323137085920403719857184506142591648953822430595558013347202898640719681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (260794923447323137085920403719857184506142591648953822430595558013347202898640719681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F02AtanP3 * (q11EdgeS005G029082F02AtanDown ^ 2)) = q11EdgeS005G029082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02AtanDown ^ 2) 3 q11EdgeS005G029082F02AtanP3 q11EdgeS005G029082F02AtanP4 q11EdgeS005G029082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2748551f3d0016b4 : q11EdgeS005G029082F02AtanP5 = N3.frac (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanP5_exact : (q11EdgeS005G029082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G029082F02AtanP5 = N3.frac (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2748551f3d0016b4
  have hBridge2 : q11EdgeS005G029082F02AtanP4 = N3.frac (260794923447323137085920403719857184506142591648953822430595558013347202898640719681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654fd1b2577684c7
  have hBridge3 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge10 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260794923447323137085920403719857184506142591648953822430595558013347202898640719681 : Int) * (714619369342374542929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F02AtanP4 * (q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F02AtanP4 * (q11EdgeS005G029082F02AtanDown ^ 2)) = q11EdgeS005G029082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02AtanDown ^ 2) 4 q11EdgeS005G029082F02AtanP4 q11EdgeS005G029082F02AtanP5 q11EdgeS005G029082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_304648763c124083 : q11EdgeS005G029082F02AtanP6 = N3.frac (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanP6_exact : (q11EdgeS005G029082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G029082F02AtanP6 = N3.frac (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_304648763c124083
  have hBridge2 : q11EdgeS005G029082F02AtanP5 = N3.frac (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2748551f3d0016b4
  have hBridge3 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26732365577 : Int) * (-26732365577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (714619369342374542929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F02AtanDown ^ 2) = (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanDown) := pow_two q11EdgeS005G029082F02AtanDown
  have hBridge10 : (q11EdgeS005G029082F02AtanDown ^ 2) = N3.frac (714619369342374542929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186369103721618907676921741758868001186757450374647440504200301337403653713419053929944841605169989685649 : Int) * (714619369342374542929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F02AtanP5 * (q11EdgeS005G029082F02AtanDown ^ 2)) = N3.frac (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F02AtanP5 * (q11EdgeS005G029082F02AtanDown ^ 2)) = q11EdgeS005G029082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F02AtanDown ^ 2) 5 q11EdgeS005G029082F02AtanP5 q11EdgeS005G029082F02AtanP6 q11EdgeS005G029082F02AtanP5_exact hBridge19
def q11EdgeS005G029082F02AtanSeries : QI := ⟨((-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833 : Rat) / (45045 * 2 ^ 520)), ((-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G029082F02AtanShifted : QI := ⟨((3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G029082F02AtanPositive : QI := ⟨((19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G029082F02AtanValue : QI := ⟨((742239518809 : Rat) / 549755813888), ((371119759405 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f4e99c697a7f86bf : q11EdgeS005G029082F02AtanSeries.lo = N3.frac (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_425420d74e824673 : q11EdgeS005G029082F02AtanSeries.hi = N3.frac (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanSeries_exact : atser q11EdgeS005G029082F02AtanRatio = q11EdgeS005G029082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082F02AtanRatio q11EdgeS005G029082F02AtanDown q11EdgeS005G029082F02AtanUp q11EdgeS005G029082F02AtanH0 q11EdgeS005G029082F02AtanP6 q11EdgeS005G029082F02AtanSeries
    q11EdgeS005G029082F02AtanDown_exact q11EdgeS005G029082F02AtanUp_exact q11EdgeS005G029082F02AtanH0_exact q11EdgeS005G029082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F02AtanDown = N3.frac (-26732365577) (1099511627776) := by simp only [q11EdgeS005G029082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F02AtanUp = N3.frac (-3341545697) (137438953472) := by simp only [q11EdgeS005G029082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F02AtanH0 = N3.frac (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b660e2c117020db
  have hBridge7 : q11EdgeS005G029082F02AtanP6 = N3.frac (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_304648763c124083
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-26732365577 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-26732365577 : Int) * (8945733440144287839417823019721502494475259967653870213672349059853955298887591358630720626956243971153265180976219649237653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-239140616676330950151632715812681285410030072237436453550800338764368187279279393627902537942748954619671327115081369406871649349470781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanH0) = N3.frac (-239140616676330950151632715812681285410030072237436453550800338764368187279279393627902537942748954619671327115081369406871649349470781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G029082F02AtanDown) = N3.frac (26732365577) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-26732365577) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (26732365577 : Int) * (133182971366446892165327737329913531698766864781539279170181978443490554590035674503700595055795991497646374637452720765725921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3560295879198981552919038198321478387170613669434234251562365845368522941247309012304702346383977157446266621877086967562684691957021417 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G029082F02AtanDown) * q11EdgeS005G029082F02AtanP6) = N3.frac (3560295879198981552919038198321478387170613669434234251562365845368522941247309012304702346383977157446266621877086967562684691957021417) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3560295879198981552919038198321478387170613669434234251562365845368522941247309012304702346383977157446266621877086967562684691957021417 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3560295879198981552919038198321478387170613669434234251562365845368522941247309012304702346383977157446266621877086967562684691957021417 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G029082F02AtanDown) * q11EdgeS005G029082F02AtanP6) / (13 : Rat)) = N3.frac (3560295879198981552919038198321478387170613669434234251562365845368522941247309012304702346383977157446266621877086967562684691957021417) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-239140616676330950151632715812681285410030072237436453550800338764368187279279393627902537942748954619671327115081369406871649349470781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3560295879198981552919038198321478387170613669434234251562365845368522941247309012304702346383977157446266621877086967562684691957021417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanH0) - (((-q11EdgeS005G029082F02AtanDown) * q11EdgeS005G029082F02AtanP6) / (13 : Rat))) = N3.frac (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-239140616676330950151632715812681285410030072237436453550800338764368187279279393627902537942748954619671327115081369406871649349470781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3560295879198981552919038198321478387170613669434234251562365845368522941247309012304702346383977157446266621877086967562684691957021417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3758342458241556272004594049478747572105806643949646131552292516040798898624862431960353518689913759443935085453835842331873467621166255955673749626666959955023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanH0) + (((-q11EdgeS005G029082F02AtanDown) * q11EdgeS005G029082F02AtanP6) / (13 : Rat))) = N3.frac (-3758342458241556272004594049478747572105806643949646131552292516040798898624862431960353518689913759443935085453835842331873467621166255955673749626666959955023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3341545697 : Int) * 1099511627776 - (-26732365577 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G029082F02AtanUp - q11EdgeS005G029082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3758342458241556272004594049478747572105806643949646131552292516040798898624862431960353518689913759443935085453835842331873467621166255955673749626666959955023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanH0) + (((-q11EdgeS005G029082F02AtanDown) * q11EdgeS005G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F02AtanUp - q11EdgeS005G029082F02AtanDown)) = N3.frac (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G029082F02AtanSeries.lo = N3.frac (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4e99c697a7f86bf
  have hBridge53 : q11EdgeS005G029082F02AtanSeries.hi = N3.frac (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_425420d74e824673
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanH0) - (((-q11EdgeS005G029082F02AtanDown) * q11EdgeS005G029082F02AtanP6) / (13 : Rat))) = q11EdgeS005G029082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G029082F02AtanDown * q11EdgeS005G029082F02AtanH0) + (((-q11EdgeS005G029082F02AtanDown) * q11EdgeS005G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F02AtanUp - q11EdgeS005G029082F02AtanDown)) = q11EdgeS005G029082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_14c521551f9d7022 : q11EdgeS005G029082F02AtanShifted.lo = N3.frac (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c47c2bbf66c627b : q11EdgeS005G029082F02AtanShifted.hi = N3.frac (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanShifted_exact : atanS q11EdgeS005G029082F02AtanReduced = q11EdgeS005G029082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082F02AtanReduced q11EdgeS005G029082F02AtanRatio q11EdgeS005G029082F02AtanIndex q11EdgeS005G029082F02AtanSeries q11EdgeS005G029082F02AtanShifted
    q11EdgeS005G029082F02AtanIndex_exact q11EdgeS005G029082F02AtanRatio_exact q11EdgeS005G029082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F02AtanSeries.lo = N3.frac (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4e99c697a7f86bf
  have hBridge9 : q11EdgeS005G029082F02AtanSeries.hi = N3.frac (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_425420d74e824673
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3758342458241556272029266899921596514267535578664013976775384868769978141988189627268757382672757610899206672714276804032976095310774468640883154541929118374833 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G029082F02AtanSeries.lo) = N3.frac (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3758342458100937108555610179416163524889773467707200528215948890550348173378537561985217176331594571031440089612941438219509706292840801891200208815045118977103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G029082F02AtanSeries.hi) = N3.frac (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082F02AtanShifted.lo = N3.frac (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14c521551f9d7022
  have hBridge21 : q11EdgeS005G029082F02AtanShifted.hi = N3.frac (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c47c2bbf66c627b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G029082F02AtanSeries.lo) = q11EdgeS005G029082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G029082F02AtanSeries.hi) = q11EdgeS005G029082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9c4528d4e797792e : q11EdgeS005G029082F02AtanPositive.lo = N3.frac (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba9162aa36d9aea8 : q11EdgeS005G029082F02AtanPositive.hi = N3.frac (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F02AtanPositive_exact : atanP q11EdgeS005G029082F02AtanMagnitude = q11EdgeS005G029082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082F02AtanMagnitude q11EdgeS005G029082F02AtanReduced q11EdgeS005G029082F02AtanShifted q11EdgeS005G029082F02AtanPositive
    q11EdgeS005G029082F02AtanReduced_exact q11EdgeS005G029082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F02AtanMagnitude = N3.frac (4841447020268665261) (1086050648250000000) := by simp only [q11EdgeS005G029082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1086050648250000000 < (4841447020268665261 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082F02AtanShifted.lo = N3.frac (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14c521551f9d7022
  have hBridge24 : q11EdgeS005G029082F02AtanShifted.hi = N3.frac (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c47c2bbf66c627b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3253783978957500327250785826881402082176177044490138042850422686119384152074763045602039069714017614699759366833585033335562327951080551690980266974439630956946767693377848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F02AtanShifted.hi) = N3.frac (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3253783978944089838761360021684066237755827748640201099221030282391415443962444465756367129955973328283168935418510628977421506364036510820317090850216757687077211542524378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F02AtanShifted.lo) = N3.frac (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082F02AtanPositive.lo = N3.frac (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c4528d4e797792e
  have hBridge46 : q11EdgeS005G029082F02AtanPositive.hi = N3.frac (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba9162aa36d9aea8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F02AtanShifted.hi) = q11EdgeS005G029082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F02AtanShifted.lo) = q11EdgeS005G029082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082F02AtanValue_exact : atanI q11EdgeS005G029082F02AtanArgument = q11EdgeS005G029082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082F02AtanArgument q11EdgeS005G029082F02AtanMagnitude q11EdgeS005G029082F02AtanPositive q11EdgeS005G029082F02AtanValue
    q11EdgeS005G029082F02AtanMagnitude_exact q11EdgeS005G029082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F02AtanArgument = N3.frac (4841447020268665261) (1086050648250000000) := by simp only [q11EdgeS005G029082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1086050648250000000 ≤ (4841447020268665261 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G029082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F02AtanPositive.lo = N3.frac (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c4528d4e797792e
  have hBridge10 : q11EdgeS005G029082F02AtanPositive.hi = N3.frac (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba9162aa36d9aea8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1484479037618 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3431421596163394581251827285336368981598347819728331007641729067639505461281174413977826789052902436815766791974676252870010279091721121873395146221346422472957197164899991552 rfl
  have hInt13 : (19907588999502996602722182800983996374753255769441788515037359640553233002109938607006566877985869736786917459164268061074666887508651543716123505004175313186538152038768164127 : Int) * 1099511627776 < ((1484479037618 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11313566397104776472222585704023551399561516276672654336585756899949529224623682118493863341829132839070402276677918086991008853019219631135323206304997769527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G029082F02AtanPositive.lo) = N3.frac (1484479037618) 1099511627776 := root129_rdn_cert (1484479037618 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1484479037620 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3431421712236530713958941918626472890384075173353143441766421949827102646299788761899690053781053540244048627422400101008563685214287971619043257457593075613317128443444330495 rfl
  have hInt17 : (19907588999516407091285333546147673074440977130238525060572551364763206636943394616690183991173438305865866341233752641812238554438958556286091776788952890221451299952253354721 : Int) * 1099511627776 ≤ (1484479037620 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11313566281031640339515471070733447490775788923047841902461064017761932039605067770572000077100981735642120441230194238852455446896652781389675095068751116386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G029082F02AtanPositive.hi) = N3.frac (1484479037620) 1099511627776 := root129_rup_cert (1484479037620 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G029082F02AtanValue.lo = N3.frac (742239518809) (549755813888) := by simp only [q11EdgeS005G029082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G029082F02AtanValue.hi = N3.frac (371119759405) (274877906944) := by simp only [q11EdgeS005G029082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1484479037618 : Int) * 549755813888 = (742239518809 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G029082F02AtanPositive.lo) = q11EdgeS005G029082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1484479037620 : Int) * 274877906944 = (371119759405 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G029082F02AtanPositive.hi) = q11EdgeS005G029082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G029082F02 : EV := ⟨⟨((86455200159 : Rat) / 137438953472), ((691641601277 : Rat) / 1099511627776)⟩, ⟨((2082839485667 : Rat) / 2199023255552), ((2082839485669 : Rat) / 2199023255552)⟩, ⟨((742239518809 : Rat) / 549755813888), ((371119759405 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G029082F02AtU_exact : edge q11EdgeS005G029082F02U q11EdgeS005G029082Y = q11EdgeS005G029082F02 := by
  refine q11Edge082_exact q11EdgeS005G029082F02U q11EdgeS005G029082Y q11EdgeS005G029082F02LogArgument q11EdgeS005G029082F02AtanArgument q11EdgeS005G029082F02LogValue q11EdgeS005G029082F02AtanValue q11EdgeS005G029082F02
    q11EdgeS005G029082F02LogArgument_exact q11EdgeS005G029082F02AtanArgument_exact q11EdgeS005G029082F02LogValue_exact q11EdgeS005G029082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F02U = N3.frac (4841447020268665261) (1924364635402445000) := by simp only [q11EdgeS005G029082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1924364635402445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1924364635402445000 ≤ (4841447020268665261 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G029082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082F02LogValue.lo = N3.frac (2082839485667) (1099511627776) := by simp only [q11EdgeS005G029082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082F02LogValue.hi = N3.frac (2082839485669) (1099511627776) := by simp only [q11EdgeS005G029082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2082839485667 : Int) * (2199023255552 : Int) = (2082839485667 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.lo) = N3.frac (2082839485667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2082839485669 : Int) * (2199023255552 : Int) = (2082839485669 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.hi) = N3.frac (2082839485669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082F02AtanValue.lo = N3.frac (742239518809) (549755813888) := by simp only [q11EdgeS005G029082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082F02AtanValue.hi = N3.frac (371119759405) (274877906944) := by simp only [q11EdgeS005G029082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2082839485667 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-116183769885 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.lo) - (1 : Rat)) = N3.frac (-116183769885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (846344517082364423520124928000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4841447020268665261 : Int) * (-116183769885 : Int) * (846344517082364423520124928000 : Int) = (-112499513302662707112023492997 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.lo) - (1 : Rat))) = N3.frac (-112499513302662707112023492997) (846344517082364423520124928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (742239518809 : Int) * (13224133079411944117501952 : Int) = (10076371381991031474178125 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.lo) = N3.frac (10076371381991031474178125) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (846344517082364423520124928000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (846344517082364423520124928000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-112499513302662707112023492997 : Int) * 13224133079411944117501952 + (10076371381991031474178125 : Int) * 846344517082364423520124928000) * (846344517082364423520124928000 : Int) = (532388255144763307235376507003 : Int) * 846344517082364423520124928000 * 13224133079411944117501952 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.lo)) = N3.frac (532388255144763307235376507003) (846344517082364423520124928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2082839485669 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-116183769883 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.hi) - (1 : Rat)) = N3.frac (-116183769883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4841447020268665261 : Int) * (-116183769883 : Int) * (4231722585411822117600624640000 : Int) = (-562497566503630641519580134463 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.hi) - (1 : Rat))) = N3.frac (-562497566503630641519580134463) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (371119759405 : Int) * (6612066539705972058750976 : Int) = (5038185691002303553640625 : Int) * 384872927080489 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.hi) = N3.frac (5038185691002303553640625) (6612066539705972058750976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-562497566503630641519580134463 : Int) * 6612066539705972058750976 + (5038185691002303553640625 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (2661941275737843632810419865537 : Int) * 4231722585411822117600624640000 * 6612066539705972058750976 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.hi)) = N3.frac (2661941275737843632810419865537) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (846344517082364423520124928000 : Nat) := by decide +kernel
  have hInt79 : (691641601272 : Int) * 846344517082364423520124928000 ≤ (532388255144763307235376507003 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (532388255144763307235376507003 : Int) * 1099511627776 < ((691641601272 : Int)+1) * 846344517082364423520124928000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.lo))) = N3.frac (691641601272) 1099511627776 := root129_rdn_cert (691641601272 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt83 : ((691641601277 : Int)-1) * 4231722585411822117600624640000 < (2661941275737843632810419865537 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2661941275737843632810419865537 : Int) * 1099511627776 ≤ (691641601277 : Int) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.hi))) = N3.frac (691641601277) 1099511627776 := root129_rup_cert (691641601277 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082F02.g.lo = N3.frac (86455200159) (137438953472) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (691641601272 : Int) * 137438953472 = (86455200159 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.lo))) = q11EdgeS005G029082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082F02.g.hi = N3.frac (691641601277) (1099511627776) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (691641601277 : Int) * 1099511627776 = (691641601277 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F02AtanValue.hi))) = q11EdgeS005G029082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082F02.l.lo = N3.frac (2082839485667) (2199023255552) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2082839485667 : Int) * 2199023255552 = (2082839485667 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.lo) = q11EdgeS005G029082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082F02.l.hi = N3.frac (2082839485669) (2199023255552) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2082839485669 : Int) * 2199023255552 = (2082839485669 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F02LogValue.hi) = q11EdgeS005G029082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082F02.a.lo = N3.frac (742239518809) (549755813888) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (742239518809 : Int) * 549755813888 = (742239518809 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082F02AtanValue.lo = q11EdgeS005G029082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082F02.a.hi = N3.frac (371119759405) (274877906944) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (371119759405 : Int) * 274877906944 = (371119759405 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082F02AtanValue.hi = q11EdgeS005G029082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082F02_exact : edge (q11EdgeS005G029082X + frequencyEdge 2) q11EdgeS005G029082Y = q11EdgeS005G029082F02 := by
  rw [q11EdgeS005G029082F02U_exact]
  exact q11EdgeS005G029082F02AtU_exact

end Li2Lean.P0.Q11Data
end
