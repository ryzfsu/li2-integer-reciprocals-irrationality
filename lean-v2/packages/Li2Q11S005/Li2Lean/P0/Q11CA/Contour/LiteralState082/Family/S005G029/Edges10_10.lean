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

def q11EdgeS005G029082F01U : Rat := ((2917082384866220261 : Rat) / 1924364635402445000)
def q11EdgeS005G029082F01LogArgument : Rat := ((9688875650661040412866801988566908121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082F01AtanArgument : Rat := ((2917082384866220261 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082F01U_exact : q11EdgeS005G029082X + frequencyEdge 1 = q11EdgeS005G029082F01U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 2 + (3 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (2917082384866220261 : Int) * 1924364635402445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X + frequencyEdge 1) = N3.frac (2917082384866220261) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082F01U = N3.frac (2917082384866220261) (1924364635402445000) := by simp only [q11EdgeS005G029082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2917082384866220261 : Int) * 1924364635402445000 = (2917082384866220261 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X + frequencyEdge 1) = q11EdgeS005G029082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082F01LogArgument_exact : q11EdgeS005G029082F01U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082F01LogArgument := by
  have hBridge1 : q11EdgeS005G029082F01U = N3.frac (2917082384866220261) (1924364635402445000) := by simp only [q11EdgeS005G029082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2917082384866220261 : Int) * (2917082384866220261 : Int) * (3703179249987585076227111978025000000 : Int) = (8509369640096795184804301988566908121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01U * q11EdgeS005G029082F01U) = N3.frac (8509369640096795184804301988566908121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01U ^ 2) = (q11EdgeS005G029082F01U * q11EdgeS005G029082F01U) := pow_two q11EdgeS005G029082F01U
  have hBridge8 : (q11EdgeS005G029082F01U ^ 2) = N3.frac (8509369640096795184804301988566908121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8509369640096795184804301988566908121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (9688875650661040412866801988566908121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082F01U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (9688875650661040412866801988566908121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082F01LogArgument = N3.frac (9688875650661040412866801988566908121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9688875650661040412866801988566908121 : Int) * 3703179249987585076227111978025000000 = (9688875650661040412866801988566908121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082F01U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082F01AtanArgument_exact : q11EdgeS005G029082F01U / q11EdgeS005G029082Y = q11EdgeS005G029082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G029082F01U = N3.frac (2917082384866220261) (1924364635402445000) := by simp only [q11EdgeS005G029082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2917082384866220261 : Int) * 384872927080489 * (1086050648250000000 : Int) = (2917082384866220261 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F01U / q11EdgeS005G029082Y) = N3.frac (2917082384866220261) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082F01AtanArgument = N3.frac (2917082384866220261) (1086050648250000000) := by simp only [q11EdgeS005G029082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2917082384866220261 : Int) * 1086050648250000000 = (2917082384866220261 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F01U / q11EdgeS005G029082Y) = q11EdgeS005G029082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082F01LogK : Int := 1
def q11EdgeS005G029082F01LogDown : Rat := ((1438362919917 : Rat) / 1099511627776)
def q11EdgeS005G029082F01LogUp : Rat := ((719181459959 : Rat) / 549755813888)
def q11EdgeS005G029082F01LogY : Rat := ((338851292141 : Rat) / 2537874547693)
theorem q11EdgeS005G029082F01LogK_exact : logRed q11EdgeS005G029082F01LogArgument = q11EdgeS005G029082F01LogK := by
  have hBridge1 : q11EdgeS005G029082F01LogArgument = N3.frac (9688875650661040412866801988566908121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1297639484995949807639074798063141719 : Int) * 9688875650661040412866801988566908121 + (3395101009370729353974154924208549011 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082F01LogArgument.num = (9688875650661040412866801988566908121 : Int) ∧ q11EdgeS005G029082F01LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-1297639484995949807639074798063141719) (3395101009370729353974154924208549011) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 9688875650661040412866801988566908121 := by decide +kernel
  have hInt6 : (9688875650661040412866801988566908121 : Nat) < 2 ^ (122 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9688875650661040412866801988566908121 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7406358499975170152454223956050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9688875650661040412866801988566908121 : Int) * 1 * (7406358499975170152454223956050000000 : Int) = (9688875650661040412866801988566908121 : Int) * 3703179249987585076227111978025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F01LogArgument / pow2z (1 : Int)) = N3.frac (9688875650661040412866801988566908121) (7406358499975170152454223956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7406358499975170152454223956050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (9688875650661040412866801988566908121 : Int) * 3 ≤ (4 : Int) * 7406358499975170152454223956050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7406358499975170152454223956050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7406358499975170152454223956050000000 ≤ (9688875650661040412866801988566908121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (122 : Int) - 121 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9688875650661040412866801988566908121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G029082F01LogDown_exact : rdn (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK) = q11EdgeS005G029082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogArgument = N3.frac (9688875650661040412866801988566908121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7406358499975170152454223956050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9688875650661040412866801988566908121 : Int) * 1 * (7406358499975170152454223956050000000 : Int) = (9688875650661040412866801988566908121 : Int) * 3703179249987585076227111978025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK) = N3.frac (9688875650661040412866801988566908121) (7406358499975170152454223956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7406358499975170152454223956050000000 : Nat) := by decide +kernel
  have hInt17 : (1438362919917 : Int) * 7406358499975170152454223956050000000 ≤ (9688875650661040412866801988566908121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9688875650661040412866801988566908121 : Int) * 1099511627776 < ((1438362919917 : Int)+1) * 7406358499975170152454223956050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK)) = N3.frac (1438362919917) 1099511627776 := root129_rdn_cert (1438362919917 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F01LogDown = N3.frac (1438362919917) (1099511627776) := by simp only [q11EdgeS005G029082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1438362919917 : Int) * 1099511627776 = (1438362919917 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK)) = q11EdgeS005G029082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F01LogUp_exact : rup (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK) = q11EdgeS005G029082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogArgument = N3.frac (9688875650661040412866801988566908121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7406358499975170152454223956050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9688875650661040412866801988566908121 : Int) * 1 * (7406358499975170152454223956050000000 : Int) = (9688875650661040412866801988566908121 : Int) * 3703179249987585076227111978025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK) = N3.frac (9688875650661040412866801988566908121) (7406358499975170152454223956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7406358499975170152454223956050000000 : Nat) := by decide +kernel
  have hInt17 : ((1438362919918 : Int)-1) * 7406358499975170152454223956050000000 < (9688875650661040412866801988566908121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9688875650661040412866801988566908121 : Int) * 1099511627776 ≤ (1438362919918 : Int) * 7406358499975170152454223956050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK)) = N3.frac (1438362919918) 1099511627776 := root129_rup_cert (1438362919918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F01LogUp = N3.frac (719181459959) (549755813888) := by simp only [q11EdgeS005G029082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1438362919918 : Int) * 549755813888 = (719181459959 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082F01LogArgument / pow2z q11EdgeS005G029082F01LogK)) = q11EdgeS005G029082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F01LogY_exact : logCoordinate q11EdgeS005G029082F01LogDown = q11EdgeS005G029082F01LogY := by
  have hBridge1 : q11EdgeS005G029082F01LogDown = N3.frac (1438362919917) (1099511627776) := by simp only [q11EdgeS005G029082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1438362919917 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (338851292141 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082F01LogDown - (1 : Rat)) = N3.frac (338851292141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1438362919917 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2537874547693 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F01LogDown + (1 : Rat)) = N3.frac (2537874547693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (338851292141 : Int) * 1099511627776 * (2537874547693 : Int) = (338851292141 : Int) * 1099511627776 * (2537874547693 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082F01LogDown - (1 : Rat)) / (q11EdgeS005G029082F01LogDown + (1 : Rat))) = N3.frac (338851292141) (2537874547693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082F01LogDown = ((q11EdgeS005G029082F01LogDown - (1 : Rat)) / (q11EdgeS005G029082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082F01LogDown = N3.frac (338851292141) (2537874547693) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (338851292141 : Int) * 2537874547693 = (338851292141 : Int) * 2537874547693 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082F01LogDown = q11EdgeS005G029082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082F01LogH0 : Rat := ((38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292 : Rat) / 38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785)
def q11EdgeS005G029082F01LogH1 : Rat := ((2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147 : Rat) / 5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465)
def q11EdgeS005G029082F01LogH2 : Rat := ((187553921999281580810336015240587463939029960657343934717706549163329042164832 : Rat) / 925814845238566090526277737804488243404713957873056456268671909190094304222785)
def q11EdgeS005G029082F01LogH3 : Rat := ((4164690514996329275063253646113422308078079393362655 : Rat) / 28748410366590571751909277153882200057607196049874693)
def q11EdgeS005G029082F01LogH4 : Rat := ((71882261201778070603119668 : Rat) / 637639914762966983830602651)
def q11EdgeS005G029082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F01LogP1 : Rat := ((114820198185625328363881 : Rat) / 6440807219827949331622249)
def q11EdgeS005G029082F01LogP2 : Rat := ((13183677911386277947568427467074644088345382161 : Rat) / 41483997642987838025843112776164790847918031818001)
def q11EdgeS005G029082F01LogP3 : Rat := ((1513752510600823429767563141107855471862433236640648984432179814126841 : Rat) / 267190431526281700007583762714138021184621632863796957076095789088050304249)
def q11EdgeS005G029082F01LogP4 : Rat := ((173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921 : Rat) / 1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001)
def q11EdgeS005G029082F01LogP5 : Rat := ((19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401 : Rat) / 11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249)
def q11EdgeS005G029082F01LogP6 : Rat := ((2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281 : Rat) / 71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001)
theorem q11EdgeS005G029082F01LogH6_exact : hsum (q11EdgeS005G029082F01LogY ^ 2) 6 0 = q11EdgeS005G029082F01LogH6 := by
  have hBridge1 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge8 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082F01LogH5_exact : hsum (q11EdgeS005G029082F01LogY ^ 2) 5 1 = q11EdgeS005G029082F01LogH5 := by
  have hBridge1 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge8 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114820198185625328363881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6440807219827949331622249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH6)) = q11EdgeS005G029082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 5 0 q11EdgeS005G029082F01LogH6 q11EdgeS005G029082F01LogH5 q11EdgeS005G029082F01LogH6_exact hBridge32
theorem q11EdgeS005G029082F01LogH4_exact : hsum (q11EdgeS005G029082F01LogY ^ 2) 4 2 = q11EdgeS005G029082F01LogH4 := by
  have hBridge1 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge8 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogH4 = N3.frac (71882261201778070603119668) (637639914762966983830602651) := by simp only [q11EdgeS005G029082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70848879418107442647844739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114820198185625328363881 : Int) * (1 : Int) * (70848879418107442647844739 : Int) = (114820198185625328363881 : Int) * 6440807219827949331622249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH5) = N3.frac (114820198185625328363881) (70848879418107442647844739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70848879418107442647844739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (637639914762966983830602651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70848879418107442647844739 + (114820198185625328363881 : Int) * 9) * (637639914762966983830602651 : Int) = (71882261201778070603119668 : Int) * 9 * 70848879418107442647844739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH5)) = N3.frac (71882261201778070603119668) (637639914762966983830602651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (637639914762966983830602651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (637639914762966983830602651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71882261201778070603119668 : Int) * 637639914762966983830602651 = (71882261201778070603119668 : Int) * 637639914762966983830602651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH5)) = q11EdgeS005G029082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 4 1 q11EdgeS005G029082F01LogH5 q11EdgeS005G029082F01LogH4 q11EdgeS005G029082F01LogH5_exact hBridge32
theorem q11EdgeS005G029082F01LogH3_exact : hsum (q11EdgeS005G029082F01LogY ^ 2) 3 3 = q11EdgeS005G029082F01LogH3 := by
  have hBridge1 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge8 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogH3 = N3.frac (4164690514996329275063253646113422308078079393362655) (28748410366590571751909277153882200057607196049874693) := by simp only [q11EdgeS005G029082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F01LogH4 = N3.frac (71882261201778070603119668) (637639914762966983830602651) := by simp only [q11EdgeS005G029082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (637639914762966983830602651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4106915766655795964558468164840314293943885149982099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114820198185625328363881 : Int) * (71882261201778070603119668 : Int) * (4106915766655795964558468164840314293943885149982099 : Int) = (8253535477219044357826497324729716304884891911508 : Int) * 6440807219827949331622249 * 637639914762966983830602651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH4) = N3.frac (8253535477219044357826497324729716304884891911508) (4106915766655795964558468164840314293943885149982099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4106915766655795964558468164840314293943885149982099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28748410366590571751909277153882200057607196049874693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4106915766655795964558468164840314293943885149982099 + (8253535477219044357826497324729716304884891911508 : Int) * 7) * (28748410366590571751909277153882200057607196049874693 : Int) = (4164690514996329275063253646113422308078079393362655 : Int) * 7 * 4106915766655795964558468164840314293943885149982099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH4)) = N3.frac (4164690514996329275063253646113422308078079393362655) (28748410366590571751909277153882200057607196049874693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28748410366590571751909277153882200057607196049874693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28748410366590571751909277153882200057607196049874693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4164690514996329275063253646113422308078079393362655 : Int) * 28748410366590571751909277153882200057607196049874693 = (4164690514996329275063253646113422308078079393362655 : Int) * 28748410366590571751909277153882200057607196049874693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH4)) = q11EdgeS005G029082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 3 2 q11EdgeS005G029082F01LogH4 q11EdgeS005G029082F01LogH3 q11EdgeS005G029082F01LogH4_exact hBridge32
theorem q11EdgeS005G029082F01LogH2_exact : hsum (q11EdgeS005G029082F01LogY ^ 2) 2 4 = q11EdgeS005G029082F01LogH2 := by
  have hBridge1 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge8 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogH2 = N3.frac (187553921999281580810336015240587463939029960657343934717706549163329042164832) (925814845238566090526277737804488243404713957873056456268671909190094304222785) := by simp only [q11EdgeS005G029082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F01LogH3 = N3.frac (4164690514996329275063253646113422308078079393362655) (28748410366590571751909277153882200057607196049874693) := by simp only [q11EdgeS005G029082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28748410366590571751909277153882200057607196049874693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (185162969047713218105255547560897648680942791574611291253734381838018860844557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114820198185625328363881 : Int) * (4164690514996329275063253646113422308078079393362655 : Int) * (185162969047713218105255547560897648680942791574611291253734381838018860844557 : Int) = (478190590313672541016093535937963051617433816546528692794433465062036264055 : Int) * 6440807219827949331622249 * 28748410366590571751909277153882200057607196049874693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH3) = N3.frac (478190590313672541016093535937963051617433816546528692794433465062036264055) (185162969047713218105255547560897648680942791574611291253734381838018860844557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (185162969047713218105255547560897648680942791574611291253734381838018860844557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (925814845238566090526277737804488243404713957873056456268671909190094304222785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 185162969047713218105255547560897648680942791574611291253734381838018860844557 + (478190590313672541016093535937963051617433816546528692794433465062036264055 : Int) * 5) * (925814845238566090526277737804488243404713957873056456268671909190094304222785 : Int) = (187553921999281580810336015240587463939029960657343934717706549163329042164832 : Int) * 5 * 185162969047713218105255547560897648680942791574611291253734381838018860844557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH3)) = N3.frac (187553921999281580810336015240587463939029960657343934717706549163329042164832) (925814845238566090526277737804488243404713957873056456268671909190094304222785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (925814845238566090526277737804488243404713957873056456268671909190094304222785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (925814845238566090526277737804488243404713957873056456268671909190094304222785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (187553921999281580810336015240587463939029960657343934717706549163329042164832 : Int) * 925814845238566090526277737804488243404713957873056456268671909190094304222785 = (187553921999281580810336015240587463939029960657343934717706549163329042164832 : Int) * 925814845238566090526277737804488243404713957873056456268671909190094304222785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH3)) = q11EdgeS005G029082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 2 3 q11EdgeS005G029082F01LogH3 q11EdgeS005G029082F01LogH2 q11EdgeS005G029082F01LogH3_exact hBridge32
theorem q11EdgeS005G029082F01LogH1_exact : hsum (q11EdgeS005G029082F01LogY ^ 2) 1 5 = q11EdgeS005G029082F01LogH1 := by
  have hBridge1 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge8 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogH1 = N3.frac (2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147) (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465) := by simp only [q11EdgeS005G029082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F01LogH2 = N3.frac (187553921999281580810336015240587463939029960657343934717706549163329042164832) (925814845238566090526277737804488243404713957873056456268671909190094304222785) := by simp only [q11EdgeS005G029082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (925814845238566090526277737804488243404713957873056456268671909190094304222785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114820198185625328363881 : Int) * (187553921999281580810336015240587463939029960657343934717706549163329042164832 : Int) * (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) = (21534978494448825323446149609752979771890206478739256152830864685570008865721214716610105256877232992 : Int) * 6440807219827949331622249 * 925814845238566090526277737804488243404713957873056456268671909190094304222785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH2) = N3.frac (21534978494448825323446149609752979771890206478739256152830864685570008865721214716610105256877232992) (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 + (21534978494448825323446149609752979771890206478739256152830864685570008865721214716610105256877232992 : Int) * 3) * (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) = (2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147 : Int) * 3 * 5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH2)) = N3.frac (2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147) (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147 : Int) * 5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 = (2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147 : Int) * 5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH2)) = q11EdgeS005G029082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 1 4 q11EdgeS005G029082F01LogH2 q11EdgeS005G029082F01LogH1 q11EdgeS005G029082F01LogH2_exact hBridge32
theorem q11EdgeS005G029082F01LogH0_exact : hsum (q11EdgeS005G029082F01LogY ^ 2) 0 6 = q11EdgeS005G029082F01LogH0 := by
  have hBridge1 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge8 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F01LogH0 = N3.frac (38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292) (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785) := by simp only [q11EdgeS005G029082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F01LogH1 = N3.frac (2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147) (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465) := by simp only [q11EdgeS005G029082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114820198185625328363881 : Int) * (2009199958306599503787274101121588543412228887976821588742003853925403678285071871421512540728596814147 : Int) * (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) = (230696737407313901740915109654766549913340844980980461537189477218087316865816502405151370880182879736118288544654452544624507 : Int) * 6440807219827949331622249 * 5962994939436452035391483854535506690921016044494246997767518967719501008258051970114707306415158743465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH1) = N3.frac (230696737407313901740915109654766549913340844980980461537189477218087316865816502405151370880182879736118288544654452544624507) (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 + (230696737407313901740915109654766549913340844980980461537189477218087316865816502405151370880182879736118288544654452544624507 : Int) * 1) * (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) = (38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292 : Int) * 1 * 38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH1)) = N3.frac (38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292) (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292 : Int) * 38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 = (38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292 : Int) * 38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F01LogY ^ 2) * q11EdgeS005G029082F01LogH1)) = q11EdgeS005G029082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 0 5 q11EdgeS005G029082F01LogH1 q11EdgeS005G029082F01LogH0 q11EdgeS005G029082F01LogH1_exact hBridge32
theorem q11EdgeS005G029082F01LogP0_exact : (q11EdgeS005G029082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F01LogP0 := by
  have hBridge1 : q11EdgeS005G029082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082F01LogP1_exact : (q11EdgeS005G029082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F01LogP1 := by
  have hBridge1 : q11EdgeS005G029082F01LogP1 = N3.frac (114820198185625328363881) (6440807219827949331622249) := by simp only [q11EdgeS005G029082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge10 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (114820198185625328363881 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 1 * 6440807219827949331622249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogP0 * (q11EdgeS005G029082F01LogY ^ 2)) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (114820198185625328363881 : Int) * 6440807219827949331622249 = (114820198185625328363881 : Int) * 6440807219827949331622249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F01LogP0 * (q11EdgeS005G029082F01LogY ^ 2)) = q11EdgeS005G029082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 0 q11EdgeS005G029082F01LogP0 q11EdgeS005G029082F01LogP1 q11EdgeS005G029082F01LogP0_exact hBridge19
theorem q11EdgeS005G029082F01LogP2_exact : (q11EdgeS005G029082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F01LogP2 := by
  have hBridge1 : q11EdgeS005G029082F01LogP2 = N3.frac (13183677911386277947568427467074644088345382161) (41483997642987838025843112776164790847918031818001) := by simp only [q11EdgeS005G029082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F01LogP1 = N3.frac (114820198185625328363881) (6440807219827949331622249) := by simp only [q11EdgeS005G029082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge10 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge9.trans hBridge8
  have hInt11 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41483997642987838025843112776164790847918031818001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (114820198185625328363881 : Int) * (114820198185625328363881 : Int) * (41483997642987838025843112776164790847918031818001 : Int) = (13183677911386277947568427467074644088345382161 : Int) * 6440807219827949331622249 * 6440807219827949331622249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogP1 * (q11EdgeS005G029082F01LogY ^ 2)) = N3.frac (13183677911386277947568427467074644088345382161) (41483997642987838025843112776164790847918031818001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41483997642987838025843112776164790847918031818001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41483997642987838025843112776164790847918031818001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13183677911386277947568427467074644088345382161 : Int) * 41483997642987838025843112776164790847918031818001 = (13183677911386277947568427467074644088345382161 : Int) * 41483997642987838025843112776164790847918031818001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F01LogP1 * (q11EdgeS005G029082F01LogY ^ 2)) = q11EdgeS005G029082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 1 q11EdgeS005G029082F01LogP1 q11EdgeS005G029082F01LogP2 q11EdgeS005G029082F01LogP1_exact hBridge19
theorem q11EdgeS005G029082F01LogP3_exact : (q11EdgeS005G029082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F01LogP3 := by
  have hBridge1 : q11EdgeS005G029082F01LogP3 = N3.frac (1513752510600823429767563141107855471862433236640648984432179814126841) (267190431526281700007583762714138021184621632863796957076095789088050304249) := by simp only [q11EdgeS005G029082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F01LogP2 = N3.frac (13183677911386277947568427467074644088345382161) (41483997642987838025843112776164790847918031818001) := by simp only [q11EdgeS005G029082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge10 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge9.trans hBridge8
  have hInt11 : (41483997642987838025843112776164790847918031818001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (267190431526281700007583762714138021184621632863796957076095789088050304249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13183677911386277947568427467074644088345382161 : Int) * (114820198185625328363881 : Int) * (267190431526281700007583762714138021184621632863796957076095789088050304249 : Int) = (1513752510600823429767563141107855471862433236640648984432179814126841 : Int) * 41483997642987838025843112776164790847918031818001 * 6440807219827949331622249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogP2 * (q11EdgeS005G029082F01LogY ^ 2)) = N3.frac (1513752510600823429767563141107855471862433236640648984432179814126841) (267190431526281700007583762714138021184621632863796957076095789088050304249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (267190431526281700007583762714138021184621632863796957076095789088050304249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (267190431526281700007583762714138021184621632863796957076095789088050304249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1513752510600823429767563141107855471862433236640648984432179814126841 : Int) * 267190431526281700007583762714138021184621632863796957076095789088050304249 = (1513752510600823429767563141107855471862433236640648984432179814126841 : Int) * 267190431526281700007583762714138021184621632863796957076095789088050304249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F01LogP2 * (q11EdgeS005G029082F01LogY ^ 2)) = q11EdgeS005G029082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 2 q11EdgeS005G029082F01LogP2 q11EdgeS005G029082F01LogP3 q11EdgeS005G029082F01LogP2_exact hBridge19
theorem q11EdgeS005G029082F01LogP4_exact : (q11EdgeS005G029082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F01LogP4 := by
  have hBridge1 : q11EdgeS005G029082F01LogP4 = N3.frac (173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921) (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001) := by simp only [q11EdgeS005G029082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F01LogP3 = N3.frac (1513752510600823429767563141107855471862433236640648984432179814126841) (267190431526281700007583762714138021184621632863796957076095789088050304249) := by simp only [q11EdgeS005G029082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge10 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge9.trans hBridge8
  have hInt11 : (267190431526281700007583762714138021184621632863796957076095789088050304249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1513752510600823429767563141107855471862433236640648984432179814126841 : Int) * (114820198185625328363881 : Int) * (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 : Int) = (173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921 : Int) * 267190431526281700007583762714138021184621632863796957076095789088050304249 * 6440807219827949331622249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogP3 * (q11EdgeS005G029082F01LogY ^ 2)) = N3.frac (173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921) (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921 : Int) * 1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 = (173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921 : Int) * 1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F01LogP3 * (q11EdgeS005G029082F01LogY ^ 2)) = q11EdgeS005G029082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 3 q11EdgeS005G029082F01LogP3 q11EdgeS005G029082F01LogP4 q11EdgeS005G029082F01LogP3_exact hBridge19
theorem q11EdgeS005G029082F01LogP5_exact : (q11EdgeS005G029082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F01LogP5 := by
  have hBridge1 : q11EdgeS005G029082F01LogP5 = N3.frac (19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401) (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249) := by simp only [q11EdgeS005G029082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F01LogP4 = N3.frac (173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921) (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001) := by simp only [q11EdgeS005G029082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge10 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge9.trans hBridge8
  have hInt11 : (1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (173809363271174452010877797370133006910734611683386668627297958279773345590957917173137029921 : Int) * (114820198185625328363881 : Int) * (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 : Int) = (19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401 : Int) * 1720922060443420500834483074902022133021938252379292062847768821852669843653117451692556221187636001 * 6440807219827949331622249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogP4 * (q11EdgeS005G029082F01LogY ^ 2)) = N3.frac (19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401) (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401 : Int) * 11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 = (19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401 : Int) * 11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F01LogP4 * (q11EdgeS005G029082F01LogY ^ 2)) = q11EdgeS005G029082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 4 q11EdgeS005G029082F01LogP4 q11EdgeS005G029082F01LogP5 q11EdgeS005G029082F01LogP4_exact hBridge19
theorem q11EdgeS005G029082F01LogP6_exact : (q11EdgeS005G029082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F01LogP6 := by
  have hBridge1 : q11EdgeS005G029082F01LogP6 = N3.frac (2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281) (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001) := by simp only [q11EdgeS005G029082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F01LogP5 = N3.frac (19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401) (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249) := by simp only [q11EdgeS005G029082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge10 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge9.trans hBridge8
  have hInt11 : (11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19956825537313598402359322364060232616744617035212318304713043523411232562059266457268316033104896184909714672683401 : Int) * (114820198185625328363881 : Int) * (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 : Int) = (2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281 : Int) * 11084127231665173372545447711168715038885186555754203399130823203124983141135137693961775025725272130995523887577250644986249 * 6440807219827949331622249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F01LogP5 * (q11EdgeS005G029082F01LogY ^ 2)) = N3.frac (2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281) (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281 : Int) * 71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 = (2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281 : Int) * 71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F01LogP5 * (q11EdgeS005G029082F01LogY ^ 2)) = q11EdgeS005G029082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01LogY ^ 2) 5 q11EdgeS005G029082F01LogP5 q11EdgeS005G029082F01LogP6 q11EdgeS005G029082F01LogP5_exact hBridge19
def q11EdgeS005G029082F01LogPositive : QI := ⟨((528747818931 : Rat) / 549755813888), ((1057495637883 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082F01LogPositive_exact : logPos q11EdgeS005G029082F01LogArgument q11EdgeS005G029082F01LogK = q11EdgeS005G029082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082F01LogArgument q11EdgeS005G029082F01LogK q11EdgeS005G029082F01LogDown q11EdgeS005G029082F01LogUp q11EdgeS005G029082F01LogY q11EdgeS005G029082F01LogH0 q11EdgeS005G029082F01LogP6 q11EdgeS005G029082F01LogPositive
    q11EdgeS005G029082F01LogDown_exact q11EdgeS005G029082F01LogUp_exact q11EdgeS005G029082F01LogY_exact q11EdgeS005G029082F01LogH0_exact q11EdgeS005G029082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F01LogDown = N3.frac (1438362919917) (1099511627776) := by simp only [q11EdgeS005G029082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F01LogUp = N3.frac (719181459959) (549755813888) := by simp only [q11EdgeS005G029082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F01LogY = N3.frac (338851292141) (2537874547693) := by simp only [q11EdgeS005G029082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082F01LogH0 = N3.frac (38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292) (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785) := by simp only [q11EdgeS005G029082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F01LogP6 = N3.frac (2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281) (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001) := by simp only [q11EdgeS005G029082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1438362919917 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2537874547693 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2537874547693 ≤ (338851292141 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (338851292141 : Int) * (38637197595127139637610891428854364159650512260669295239525491876046153900899068611982701835018250813635608558999827937421977292 : Int) * (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 : Int) = (13092264329815969031381789042842163066804535694500353705397033017906837455472997060793753872736266090518050542145970731192107893765360062172 : Int) * 2537874547693 * 38406500857719825735869976319199597609737171415688314777988302398828066584033252109577550464138067933899490270455173484877352785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0) = N3.frac (13092264329815969031381789042842163066804535694500353705397033017906837455472997060793753872736266090518050542145970731192107893765360062172) (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (13092264329815969031381789042842163066804535694500353705397033017906837455472997060793753872736266090518050542145970731192107893765360062172 : Int) * (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 : Int) = (26184528659631938062763578085684326133609071389000707410794066035813674910945994121587507745472532181036101084291941462384215787530720124344 : Int) * 1 * 97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) = N3.frac (26184528659631938062763578085684326133609071389000707410794066035813674910945994121587507745472532181036101084291941462384215787530720124344) (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (181180708231208377172274444428967255877260629695864112652574825846073251668014245831833463691810614368361022914408215185332110147969517892071110363374668158169693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (338851292141 : Int) * (2291446663350296050115903636628658680916003715813370693995498116883551605148464975917240993532195820110785370013070459297798835591236639281 : Int) * (181180708231208377172274444428967255877260629695864112652574825846073251668014245831833463691810614368361022914408215185332110147969517892071110363374668158169693 : Int) = (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621 : Int) * 2537874547693 * 71390726699200629781850445419256926414856226417865070201594299765979883138088853222238446764641976119107251310427713599353776340788271000341467454001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) = N3.frac (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621) (181180708231208377172274444428967255877260629695864112652574825846073251668014245831833463691810614368361022914408215185332110147969517892071110363374668158169693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2537874547693 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (338851292141 : Int) * (338851292141 : Int) * (6440807219827949331622249 : Int) = (114820198185625328363881 : Int) * 2537874547693 * 2537874547693 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) = N3.frac (114820198185625328363881) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082F01LogY ^ 2) = (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogY) := pow_two q11EdgeS005G029082F01LogY
  have hBridge38 : (q11EdgeS005G029082F01LogY ^ 2) = N3.frac (114820198185625328363881) (6440807219827949331622249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6440807219827949331622249 - (114820198185625328363881 : Int) * 1) * (6440807219827949331622249 : Int) = (6325987021642324003258368 : Int) * 1 * 6440807219827949331622249 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2)) = N3.frac (6325987021642324003258368) (6440807219827949331622249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (181180708231208377172274444428967255877260629695864112652574825846073251668014245831833463691810614368361022914408215185332110147969517892071110363374668158169693 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6440807219827949331622249 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (177950801774378419192334623813230823511888449287112269877980539482760569363401807054130605506963800918181888301507640333828847575288412089951738262093305768574976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6325987021642324003258368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621 : Int) * 6440807219827949331622249 * (177950801774378419192334623813230823511888449287112269877980539482760569363401807054130605506963800918181888301507640333828847575288412089951738262093305768574976 : Int) = (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621 : Int) * 181180708231208377172274444428967255877260629695864112652574825846073251668014245831833463691810614368361022914408215185332110147969517892071110363374668158169693 * (6325987021642324003258368 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))) = N3.frac (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621) (177950801774378419192334623813230823511888449287112269877980539482760569363401807054130605506963800918181888301507640333828847575288412089951738262093305768574976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (177950801774378419192334623813230823511888449287112269877980539482760569363401807054130605506963800918181888301507640333828847575288412089951738262093305768574976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621 : Int) * (88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 : Int) = (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621 : Int) * 1 * 177950801774378419192334623813230823511888449287112269877980539482760569363401807054130605506963800918181888301507640333828847575288412089951738262093305768574976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2)))) = N3.frac (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621) (88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G029082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G029082F01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G029082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((719181459959 : Int) * 1099511627776 - (1438362919917 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082F01LogUp - q11EdgeS005G029082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1438362919917 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1438362919917 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1438362919917 : Int) = (1 : Int) * 1099511627776 * (1438362919917 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082F01LogUp - q11EdgeS005G029082F01LogDown) / q11EdgeS005G029082F01LogDown) = N3.frac (1) (1438362919917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((26184528659631938062763578085684326133609071389000707410794066035813674910945994121587507745472532181036101084291941462384215787530720124344 : Int) * 88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 - (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621 : Int) * 97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005) * (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 : Int) = (119511535687786618060144233673640226267351933486328563177432767905265619019282431907077315928081270747444482172462152812996030100208629140624990518028067530654767 : Int) * 97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 * 88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) = N3.frac (119511535687786618060144233673640226267351933486328563177432767905265619019282431907077315928081270747444482172462152812996030100208629140624990518028067530654767) (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((119511535687786618060144233673640226267351933486328563177432767905265619019282431907077315928081270747444482172462152812996030100208629140624990518028067530654767 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440) * (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 : Int) = (40805509281970682501945465121139770669695324512069797943676627928424696181518622083383268951582677945142600327873138884811202190842579701171720035171969537828497403544613345023 : Int) * 444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) + ((q11EdgeS005G029082F01LogK : Rat) * L2.lo)) = N3.frac (40805509281970682501945465121139770669695324512069797943676627928424696181518622083383268951582677945142600327873138884811202190842579701171720035171969537828497403544613345023) (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (21184619258854573713373169501575098037129577296084794033092921366995305876595453220729833988924262014069272416846147658789148520867668105946635507392060210544640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((26184528659631938062763578085684326133609071389000707410794066035813674910945994121587507745472532181036101084291941462384215787530720124344 : Int) * 88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 + (776459662748430844696662440085461931020044476589318014464996446942923709433811985232239557338079177329578816399247719191935482957175754916469167190621 : Int) * 97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005) * (21184619258854573713373169501575098037129577296084794033092921366995305876595453220729833988924262014069272416846147658789148520867668105946635507392060210544640 : Int) = (5691025509311962604172787720028897650866978704596619425872664192853123023271984238162639799066841253372632092655140046523262252006094474771273717485369485836237 : Int) * 97470880992756519286739797036947299775599327839199190351452470662870686375227077273265963957481281374848075891854677649164958274811068875005 * 88975400887189209596167311906615411755944224643556134938990269741380284681700903527065302753481900459090944150753820166914423787644206044975869131046652884287488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) = N3.frac (5691025509311962604172787720028897650866978704596619425872664192853123023271984238162639799066841253372632092655140046523262252006094474771273717485369485836237) (21184619258854573713373169501575098037129577296084794033092921366995305876595453220729833988924262014069272416846147658789148520867668105946635507392060210544640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (21184619258854573713373169501575098037129577296084794033092921366995305876595453220729833988924262014069272416846147658789148520867668105946635507392060210544640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1438362919917 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5691025509311962604172787720028897650866978704596619425872664192853123023271984238162639799066841253372632092655140046523262252006094474771273717485369485836237 : Int) * 1438362919917 + (1 : Int) * 21184619258854573713373169501575098037129577296084794033092921366995305876595453220729833988924262014069272416846147658789148520867668105946635507392060210544640) * (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 : Int) = (119511535695860508676145443994737295726596895616702736822051631670589831048724453515416648792970360680417389358564606140476399700675381165925107775930476941753297 : Int) * 21184619258854573713373169501575098037129577296084794033092921366995305876595453220729833988924262014069272416846147658789148520867668105946635507392060210544640 * 1438362919917 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) + ((q11EdgeS005G029082F01LogUp - q11EdgeS005G029082F01LogDown) / q11EdgeS005G029082F01LogDown)) = N3.frac (119511535695860508676145443994737295726596895616702736822051631670589831048724453515416648792970360680417389358564606140476399700675381165925107775930476941753297) (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((119511535695860508676145443994737295726596895616702736822051631670589831048724453515416648792970360680417389358564606140476399700675381165925107775930476941753297 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440) * (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 : Int) = (40805509282740668713383270995538289757222198929365945357254526420145085805555122342500989964489476732317610408198252451188443737589837041234308667454286741476436069473953065217 : Int) * 444877004435946047980836559533077058779721123217780674694951348706901423408504517635326513767409502295454720753769100834572118938221030224879345655233264421437440 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) + ((q11EdgeS005G029082F01LogUp - q11EdgeS005G029082F01LogDown) / q11EdgeS005G029082F01LogDown)) + ((q11EdgeS005G029082F01LogK : Rat) * L2.hi)) = N3.frac (40805509282740668713383270995538289757222198929365945357254526420145085805555122342500989964489476732317610408198252451188443737589837041234308667454286741476436069473953065217) (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1057495637862 : Int) * 42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 ≤ (40805509281970682501945465121139770669695324512069797943676627928424696181518622083383268951582677945142600327873138884811202190842579701171720035171969537828497403544613345023 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (40805509281970682501945465121139770669695324512069797943676627928424696181518622083383268951582677945142600327873138884811202190842579701171720035171969537828497403544613345023 : Int) * 1099511627776 < ((1057495637862 : Int)+1) * 42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) + ((q11EdgeS005G029082F01LogK : Rat) * L2.lo))) = N3.frac (1057495637862) 1099511627776 := root129_rdn_cert (1057495637862 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1057495637883 : Int)-1) * 42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 < (40805509282740668713383270995538289757222198929365945357254526420145085805555122342500989964489476732317610408198252451188443737589837041234308667454286741476436069473953065217 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (40805509282740668713383270995538289757222198929365945357254526420145085805555122342500989964489476732317610408198252451188443737589837041234308667454286741476436069473953065217 : Int) * 1099511627776 ≤ (1057495637883 : Int) * 42426777309031109617313056901271539571735489198473041028494963522615568486071063769848491074315023641152832103135023196656429189512351057517942967913938944000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) + ((q11EdgeS005G029082F01LogUp - q11EdgeS005G029082F01LogDown) / q11EdgeS005G029082F01LogDown)) + ((q11EdgeS005G029082F01LogK : Rat) * L2.hi))) = N3.frac (1057495637883) 1099511627776 := root129_rup_cert (1057495637883 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082F01LogPositive.lo = N3.frac (528747818931) (549755813888) := by simp only [q11EdgeS005G029082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082F01LogPositive.hi = N3.frac (1057495637883) (1099511627776) := by simp only [q11EdgeS005G029082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1057495637862 : Int) * 549755813888 = (528747818931 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) + ((q11EdgeS005G029082F01LogK : Rat) * L2.lo))) = q11EdgeS005G029082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1057495637883 : Int) * 1099511627776 = (1057495637883 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F01LogY * q11EdgeS005G029082F01LogP6) / ((1 : Rat) - (q11EdgeS005G029082F01LogY ^ 2))))) + ((q11EdgeS005G029082F01LogUp - q11EdgeS005G029082F01LogDown) / q11EdgeS005G029082F01LogDown)) + ((q11EdgeS005G029082F01LogK : Rat) * L2.hi))) = q11EdgeS005G029082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082F01LogValue : QI := ⟨((528747818931 : Rat) / 549755813888), ((1057495637883 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082F01LogValue_exact : logI q11EdgeS005G029082F01LogArgument = q11EdgeS005G029082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082F01LogArgument q11EdgeS005G029082F01LogK q11EdgeS005G029082F01LogPositive q11EdgeS005G029082F01LogValue q11EdgeS005G029082F01LogK_exact q11EdgeS005G029082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F01LogArgument = N3.frac (9688875650661040412866801988566908121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (9688875650661040412866801988566908121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F01LogPositive.lo = N3.frac (528747818931) (549755813888) := by simp only [q11EdgeS005G029082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082F01LogPositive.hi = N3.frac (1057495637883) (1099511627776) := by simp only [q11EdgeS005G029082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082F01LogValue.lo = N3.frac (528747818931) (549755813888) := by simp only [q11EdgeS005G029082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082F01LogValue.hi = N3.frac (1057495637883) (1099511627776) := by simp only [q11EdgeS005G029082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (528747818931 : Int) * 549755813888 = (528747818931 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082F01LogPositive.lo = q11EdgeS005G029082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1057495637883 : Int) * 1099511627776 = (1057495637883 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082F01LogPositive.hi = q11EdgeS005G029082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082F01AtanMagnitude : Rat := ((2917082384866220261 : Rat) / 1086050648250000000)
def q11EdgeS005G029082F01AtanReduced : Rat := ((1086050648250000000 : Rat) / 2917082384866220261)
def q11EdgeS005G029082F01AtanRatio : Rat := ((1427120208133779739 : Rat) / 12754380187714881044)
def q11EdgeS005G029082F01AtanDown : Rat := ((3844598973 : Rat) / 34359738368)
def q11EdgeS005G029082F01AtanUp : Rat := ((123027167137 : Rat) / 1099511627776)
def q11EdgeS005G029082F01AtanIndex : Nat := 1
theorem q11EdgeS005G029082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082F01AtanArgument = q11EdgeS005G029082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082F01AtanArgument = N3.frac (2917082384866220261) (1086050648250000000) := by simp only [q11EdgeS005G029082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1086050648250000000 ≤ (2917082384866220261 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G029082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082F01AtanMagnitude = N3.frac (2917082384866220261) (1086050648250000000) := by simp only [q11EdgeS005G029082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2917082384866220261 : Int) * 1086050648250000000 = (2917082384866220261 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F01AtanArgument = q11EdgeS005G029082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082F01AtanMagnitude = q11EdgeS005G029082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G029082F01AtanMagnitude = N3.frac (2917082384866220261) (1086050648250000000) := by simp only [q11EdgeS005G029082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1086050648250000000 < (2917082384866220261 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1086050648250000000 * (2917082384866220261 : Int) = (1086050648250000000 : Int) * 1 * (2917082384866220261 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082F01AtanMagnitude) = N3.frac (1086050648250000000) (2917082384866220261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082F01AtanReduced = N3.frac (1086050648250000000) (2917082384866220261) := by simp only [q11EdgeS005G029082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1086050648250000000 : Int) * 2917082384866220261 = (1086050648250000000 : Int) * 2917082384866220261 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082F01AtanMagnitude) = q11EdgeS005G029082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082F01AtanIndex_exact : atIdx q11EdgeS005G029082F01AtanReduced = q11EdgeS005G029082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G029082F01AtanReduced = N3.frac (1086050648250000000) (2917082384866220261) := by simp only [q11EdgeS005G029082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2917082384866220261 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2917082384866220261 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2917082384866220261 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1086050648250000000 : Int) * 8 < (3 : Int) * 2917082384866220261 := by decide +kernel
  have hBridge25 : q11EdgeS005G029082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G029082F01AtanIndex]
theorem q11EdgeS005G029082F01AtanRatio_exact : (q11EdgeS005G029082F01AtanReduced - (q11EdgeS005G029082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082F01AtanReduced * ((q11EdgeS005G029082F01AtanIndex : Rat) / 4)) = q11EdgeS005G029082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G029082F01AtanReduced = N3.frac (1086050648250000000) (2917082384866220261) := by simp only [q11EdgeS005G029082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G029082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G029082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11668329539464881044 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1086050648250000000 : Int) * 4 - (1 : Int) * 2917082384866220261) * (11668329539464881044 : Int) = (1427120208133779739 : Int) * 2917082384866220261 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082F01AtanReduced - ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1427120208133779739) (11668329539464881044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1086050648250000000 : Int) * (1 : Int) * (2917082384866220261 : Int) = (271512662062500000 : Int) * 2917082384866220261 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F01AtanReduced * ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (271512662062500000) (2917082384866220261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2917082384866220261 + (271512662062500000 : Int) * 1) * (2917082384866220261 : Int) = (3188595046928720261 : Int) * 1 * 2917082384866220261 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082F01AtanReduced * ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3188595046928720261) (2917082384866220261) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11668329539464881044 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2917082384866220261 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12754380187714881044 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3188595046928720261 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1427120208133779739 : Int) * 2917082384866220261 * (12754380187714881044 : Int) = (1427120208133779739 : Int) * 11668329539464881044 * (3188595046928720261 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082F01AtanReduced - ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F01AtanReduced * ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1427120208133779739) (12754380187714881044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082F01AtanRatio = N3.frac (1427120208133779739) (12754380187714881044) := by simp only [q11EdgeS005G029082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12754380187714881044 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12754380187714881044 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1427120208133779739 : Int) * 12754380187714881044 = (1427120208133779739 : Int) * 12754380187714881044 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082F01AtanReduced - ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F01AtanReduced * ((q11EdgeS005G029082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082F01AtanDown_exact : rdn q11EdgeS005G029082F01AtanRatio = q11EdgeS005G029082F01AtanDown := by
  have hBridge1 : q11EdgeS005G029082F01AtanRatio = N3.frac (1427120208133779739) (12754380187714881044) := by simp only [q11EdgeS005G029082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12754380187714881044 : Nat) := by decide +kernel
  have hInt3 : (123027167136 : Int) * 12754380187714881044 ≤ (1427120208133779739 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1427120208133779739 : Int) * 1099511627776 < ((123027167136 : Int)+1) * 12754380187714881044 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082F01AtanRatio) = N3.frac (123027167136) 1099511627776 := root129_rdn_cert (123027167136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123027167136 : Int) * 34359738368 = (3844598973 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082F01AtanRatio) = q11EdgeS005G029082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082F01AtanUp_exact : rup q11EdgeS005G029082F01AtanRatio = q11EdgeS005G029082F01AtanUp := by
  have hBridge1 : q11EdgeS005G029082F01AtanRatio = N3.frac (1427120208133779739) (12754380187714881044) := by simp only [q11EdgeS005G029082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12754380187714881044 : Nat) := by decide +kernel
  have hInt3 : ((123027167137 : Int)-1) * 12754380187714881044 < (1427120208133779739 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1427120208133779739 : Int) * 1099511627776 ≤ (123027167137 : Int) * 12754380187714881044 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082F01AtanRatio) = N3.frac (123027167137) 1099511627776 := root129_rup_cert (123027167137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F01AtanUp = N3.frac (123027167137) (1099511627776) := by simp only [q11EdgeS005G029082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123027167137 : Int) * 1099511627776 = (123027167137 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082F01AtanRatio) = q11EdgeS005G029082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082F01AtanH0 : Rat := ((879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453 : Rat) / (385 * 2 ^ 350))
def q11EdgeS005G029082F01AtanH1 : Rat := ((742358877101003977288915524209474401283167347475869549119214301000309056446585157587209 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS005G029082F01AtanH2 : Rat := ((125581682220484384321865932525256098866715523619624433200400962773 : Rat) / (385 * 2 ^ 210))
def q11EdgeS005G029082F01AtanH3 : Rat := ((15183995028014807988083090597898604229262135 : Rat) / (77 * 2 ^ 140))
def q11EdgeS005G029082F01AtanH4 : Rat := ((12853479356522790445103 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G029082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F01AtanP1 : Rat := ((14780941263192654729 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G029082F01AtanP2 : Rat := ((218476224625951271635813481298606063441 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G029082F01AtanP3 : Rat := ((3229284243600270369397372762902448220431202185212982662489 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G029082F01AtanP4 : Rat := ((47731860726809116861796659587320093288041428447454049399423677365730516760481 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G029082F01AtanP5 : Rat := ((705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G029082F01AtanP6 : Rat := ((10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G029082F01AtanH6_exact : hsum (-q11EdgeS005G029082F01AtanDown ^ 2) 6 0 = q11EdgeS005G029082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge8 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (-14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082F01AtanH5_exact : hsum (-q11EdgeS005G029082F01AtanDown ^ 2) 5 1 = q11EdgeS005G029082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge8 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (-14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-14780941263192654729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH6)) = q11EdgeS005G029082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F01AtanDown ^ 2) 5 0 q11EdgeS005G029082F01AtanH6 q11EdgeS005G029082F01AtanH5 q11EdgeS005G029082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1277785ba9bdc69 : q11EdgeS005G029082F01AtanH4 = N3.frac (12853479356522790445103) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanH4_exact : hsum (-q11EdgeS005G029082F01AtanDown ^ 2) 4 2 = q11EdgeS005G029082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge8 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (-14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F01AtanH4 = N3.frac (12853479356522790445103) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a1277785ba9bdc69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14780941263192654729 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-14780941263192654729 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH5) = N3.frac (-14780941263192654729) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-14780941263192654729 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12853479356522790445103 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH5)) = N3.frac (12853479356522790445103) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12853479356522790445103 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12853479356522790445103 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH5)) = q11EdgeS005G029082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F01AtanDown ^ 2) 4 1 q11EdgeS005G029082F01AtanH5 q11EdgeS005G029082F01AtanH4 q11EdgeS005G029082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_452e2d687b4219c0 : q11EdgeS005G029082F01AtanH3 = N3.frac (15183995028014807988083090597898604229262135) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanH3_exact : hsum (-q11EdgeS005G029082F01AtanDown ^ 2) 3 3 = q11EdgeS005G029082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge8 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (-14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F01AtanH3 = N3.frac (15183995028014807988083090597898604229262135) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_452e2d687b4219c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F01AtanH4 = N3.frac (12853479356522790445103) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a1277785ba9bdc69
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14780941263192654729 : Int) * (12853479356522790445103 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-21109613710713631674673673506734900871343 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH4) = N3.frac (-21109613710713631674673673506734900871343) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-21109613710713631674673673506734900871343 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15183995028014807988083090597898604229262135 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH4)) = N3.frac (15183995028014807988083090597898604229262135) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15183995028014807988083090597898604229262135 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15183995028014807988083090597898604229262135 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH4)) = q11EdgeS005G029082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F01AtanDown ^ 2) 3 2 q11EdgeS005G029082F01AtanH4 q11EdgeS005G029082F01AtanH3 q11EdgeS005G029082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_caa4211dfbd35a33 : q11EdgeS005G029082F01AtanH2 = N3.frac (125581682220484384321865932525256098866715523619624433200400962773) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanH2_exact : hsum (-q11EdgeS005G029082F01AtanDown ^ 2) 2 4 = q11EdgeS005G029082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge8 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (-14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F01AtanH2 = N3.frac (125581682220484384321865932525256098866715523619624433200400962773) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_caa4211dfbd35a33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F01AtanH3 = N3.frac (15183995028014807988083090597898604229262135) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_452e2d687b4219c0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14780941263192654729 : Int) * (15183995028014807988083090597898604229262135 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-224433738649696184813338906331978003391027606832243255488386415 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH3) = N3.frac (-224433738649696184813338906331978003391027606832243255488386415) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-224433738649696184813338906331978003391027606832243255488386415 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (125581682220484384321865932525256098866715523619624433200400962773 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH3)) = N3.frac (125581682220484384321865932525256098866715523619624433200400962773) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (125581682220484384321865932525256098866715523619624433200400962773 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (125581682220484384321865932525256098866715523619624433200400962773 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH3)) = q11EdgeS005G029082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F01AtanDown ^ 2) 2 3 q11EdgeS005G029082F01AtanH3 q11EdgeS005G029082F01AtanH2 q11EdgeS005G029082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1c305ac0d74cd65 : q11EdgeS005G029082F01AtanH1 = N3.frac (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanH1_exact : hsum (-q11EdgeS005G029082F01AtanDown ^ 2) 1 5 = q11EdgeS005G029082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge8 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (-14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F01AtanH1 = N3.frac (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a1c305ac0d74cd65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F01AtanH2 = N3.frac (125581682220484384321865932525256098866715523619624433200400962773) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_caa4211dfbd35a33
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14780941263192654729 : Int) * (125581682220484384321865932525256098866715523619624433200400962773 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-1856215468633905005025769972526792591386428519734722187577825583056364452473371403517 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH2) = N3.frac (-1856215468633905005025769972526792591386428519734722187577825583056364452473371403517) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-1856215468633905005025769972526792591386428519734722187577825583056364452473371403517 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH2)) = N3.frac (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH2)) = q11EdgeS005G029082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F01AtanDown ^ 2) 1 4 q11EdgeS005G029082F01AtanH2 q11EdgeS005G029082F01AtanH1 q11EdgeS005G029082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dfe859a5bce18b53 : q11EdgeS005G029082F01AtanH0 = N3.frac (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanH0_exact : hsum (-q11EdgeS005G029082F01AtanDown ^ 2) 0 6 = q11EdgeS005G029082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge8 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (-14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F01AtanH0 = N3.frac (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_dfe859a5bce18b53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F01AtanH1 = N3.frac (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a1c305ac0d74cd65
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14780941263192654729 : Int) * (742358877101003977288915524209474401283167347475869549119214301000309056446585157587209 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-3657587652879864818308494857060537936163019207883994990990337483273361576012021893803365865205117681253787 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH1) = N3.frac (-3657587652879864818308494857060537936163019207883994990990337483273361576012021893803365865205117681253787) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-3657587652879864818308494857060537936163019207883994990990337483273361576012021893803365865205117681253787 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH1)) = N3.frac (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F01AtanDown ^ 2)) * q11EdgeS005G029082F01AtanH1)) = q11EdgeS005G029082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F01AtanDown ^ 2) 0 5 q11EdgeS005G029082F01AtanH1 q11EdgeS005G029082F01AtanH0 q11EdgeS005G029082F01AtanH1_exact hBridge33
theorem q11EdgeS005G029082F01AtanP0_exact : (q11EdgeS005G029082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G029082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca6a882a696e547d : q11EdgeS005G029082F01AtanP1 = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanP1_exact : (q11EdgeS005G029082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G029082F01AtanP1 = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ca6a882a696e547d
  have hBridge2 : q11EdgeS005G029082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge10 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14780941263192654729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F01AtanP0 * (q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14780941263192654729 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (14780941263192654729 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F01AtanP0 * (q11EdgeS005G029082F01AtanDown ^ 2)) = q11EdgeS005G029082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01AtanDown ^ 2) 0 q11EdgeS005G029082F01AtanP0 q11EdgeS005G029082F01AtanP1 q11EdgeS005G029082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_73b78b9d3b890b52 : q11EdgeS005G029082F01AtanP2 = N3.frac (218476224625951271635813481298606063441) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanP2_exact : (q11EdgeS005G029082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G029082F01AtanP2 = N3.frac (218476224625951271635813481298606063441) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_73b78b9d3b890b52
  have hBridge2 : q11EdgeS005G029082F01AtanP1 = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ca6a882a696e547d
  have hBridge3 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge10 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14780941263192654729 : Int) * (14780941263192654729 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (218476224625951271635813481298606063441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F01AtanP1 * (q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (218476224625951271635813481298606063441) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218476224625951271635813481298606063441 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (218476224625951271635813481298606063441 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F01AtanP1 * (q11EdgeS005G029082F01AtanDown ^ 2)) = q11EdgeS005G029082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01AtanDown ^ 2) 1 q11EdgeS005G029082F01AtanP1 q11EdgeS005G029082F01AtanP2 q11EdgeS005G029082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1800dfb1728b240a : q11EdgeS005G029082F01AtanP3 = N3.frac (3229284243600270369397372762902448220431202185212982662489) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanP3_exact : (q11EdgeS005G029082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G029082F01AtanP3 = N3.frac (3229284243600270369397372762902448220431202185212982662489) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_1800dfb1728b240a
  have hBridge2 : q11EdgeS005G029082F01AtanP2 = N3.frac (218476224625951271635813481298606063441) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_73b78b9d3b890b52
  have hBridge3 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge10 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218476224625951271635813481298606063441 : Int) * (14780941263192654729 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (3229284243600270369397372762902448220431202185212982662489 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F01AtanP2 * (q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (3229284243600270369397372762902448220431202185212982662489) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3229284243600270369397372762902448220431202185212982662489 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (3229284243600270369397372762902448220431202185212982662489 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F01AtanP2 * (q11EdgeS005G029082F01AtanDown ^ 2)) = q11EdgeS005G029082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01AtanDown ^ 2) 2 q11EdgeS005G029082F01AtanP2 q11EdgeS005G029082F01AtanP3 q11EdgeS005G029082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0be82be1f8cde78 : q11EdgeS005G029082F01AtanP4 = N3.frac (47731860726809116861796659587320093288041428447454049399423677365730516760481) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanP4_exact : (q11EdgeS005G029082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G029082F01AtanP4 = N3.frac (47731860726809116861796659587320093288041428447454049399423677365730516760481) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f0be82be1f8cde78
  have hBridge2 : q11EdgeS005G029082F01AtanP3 = N3.frac (3229284243600270369397372762902448220431202185212982662489) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_1800dfb1728b240a
  have hBridge3 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge10 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3229284243600270369397372762902448220431202185212982662489 : Int) * (14780941263192654729 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (47731860726809116861796659587320093288041428447454049399423677365730516760481 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F01AtanP3 * (q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (47731860726809116861796659587320093288041428447454049399423677365730516760481) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47731860726809116861796659587320093288041428447454049399423677365730516760481 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (47731860726809116861796659587320093288041428447454049399423677365730516760481 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F01AtanP3 * (q11EdgeS005G029082F01AtanDown ^ 2)) = q11EdgeS005G029082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01AtanDown ^ 2) 3 q11EdgeS005G029082F01AtanP3 q11EdgeS005G029082F01AtanP4 q11EdgeS005G029082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_384888a266bc9d83 : q11EdgeS005G029082F01AtanP5 = N3.frac (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanP5_exact : (q11EdgeS005G029082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G029082F01AtanP5 = N3.frac (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_384888a266bc9d83
  have hBridge2 : q11EdgeS005G029082F01AtanP4 = N3.frac (47731860726809116861796659587320093288041428447454049399423677365730516760481) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f0be82be1f8cde78
  have hBridge3 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge10 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47731860726809116861796659587320093288041428447454049399423677365730516760481 : Int) * (14780941263192654729 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F01AtanP4 * (q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F01AtanP4 * (q11EdgeS005G029082F01AtanDown ^ 2)) = q11EdgeS005G029082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01AtanDown ^ 2) 4 q11EdgeS005G029082F01AtanP4 q11EdgeS005G029082F01AtanP5 q11EdgeS005G029082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2bdc70524a3a953 : q11EdgeS005G029082F01AtanP6 = N3.frac (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanP6_exact : (q11EdgeS005G029082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G029082F01AtanP6 = N3.frac (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e2bdc70524a3a953
  have hBridge2 : q11EdgeS005G029082F01AtanP5 = N3.frac (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_384888a266bc9d83
  have hBridge3 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3844598973 : Int) * (3844598973 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14780941263192654729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F01AtanDown ^ 2) = (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanDown) := pow_two q11EdgeS005G029082F01AtanDown
  have hBridge10 : (q11EdgeS005G029082F01AtanDown ^ 2) = N3.frac (14780941263192654729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (705521829785857814440108467453522884376121298601097926402698951821323918642384947221023424964649 : Int) * (14780941263192654729 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F01AtanP5 * (q11EdgeS005G029082F01AtanDown ^ 2)) = N3.frac (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F01AtanP5 * (q11EdgeS005G029082F01AtanDown ^ 2)) = q11EdgeS005G029082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F01AtanDown ^ 2) 5 q11EdgeS005G029082F01AtanP5 q11EdgeS005G029082F01AtanP6 q11EdgeS005G029082F01AtanP5_exact hBridge19
def q11EdgeS005G029082F01AtanSeries : QI := ⟨((51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523 : Rat) / (5005 * 2 ^ 455)), ((51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS005G029082F01AtanShifted : QI := ⟨((15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523 : Rat) / (477313995361328125 * 2 ^ 455)), ((15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G029082F01AtanPositive : QI := ⟨((53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179 : Rat) / (477313995361328125 * 2 ^ 455)), ((53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G029082F01AtanValue : QI := ⟨((1335234378749 : Rat) / 1099511627776), ((1335234378751 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_75eed83482f7242a : q11EdgeS005G029082F01AtanSeries.lo = N3.frac (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a263740f3932e719 : q11EdgeS005G029082F01AtanSeries.hi = N3.frac (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanSeries_exact : atser q11EdgeS005G029082F01AtanRatio = q11EdgeS005G029082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082F01AtanRatio q11EdgeS005G029082F01AtanDown q11EdgeS005G029082F01AtanUp q11EdgeS005G029082F01AtanH0 q11EdgeS005G029082F01AtanP6 q11EdgeS005G029082F01AtanSeries
    q11EdgeS005G029082F01AtanDown_exact q11EdgeS005G029082F01AtanUp_exact q11EdgeS005G029082F01AtanH0_exact q11EdgeS005G029082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F01AtanDown = N3.frac (3844598973) (34359738368) := by simp only [q11EdgeS005G029082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F01AtanUp = N3.frac (123027167137) (1099511627776) := by simp only [q11EdgeS005G029082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F01AtanH0 = N3.frac (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_dfe859a5bce18b53
  have hBridge7 : q11EdgeS005G029082F01AtanP6 = N3.frac (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e2bdc70524a3a953
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 34359738368 ≤ (3844598973 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3844598973 : Int) * (879339379503297667151857549834242934270514501621904237647981365680691945718054629213153777082193271642276453 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (3380707275356835461245327371135026705328926557117179866365777094019125700437004575030786809461271188743406074585882769 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanH0) = N3.frac (3380707275356835461245327371135026705328926557117179866365777094019125700437004575030786809461271188743406074585882769) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3844598973 : Int) * (10428276725964970340229775054052960319917653085770892500322512691656229623781803823076569043070110291450903287675121 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (40092541990804727404022853756833030733565160498125054220033334463121006080643699354287651043350938793508873459718093754250733 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanP6) = N3.frac (40092541990804727404022853756833030733565160498125054220033334463121006080643699354287651043350938793508873459718093754250733) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (40092541990804727404022853756833030733565160498125054220033334463121006080643699354287651043350938793508873459718093754250733 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (40092541990804727404022853756833030733565160498125054220033334463121006080643699354287651043350938793508873459718093754250733 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanP6) / (13 : Rat)) = N3.frac (40092541990804727404022853756833030733565160498125054220033334463121006080643699354287651043350938793508873459718093754250733) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3380707275356835461245327371135026705328926557117179866365777094019125700437004575030786809461271188743406074585882769 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (40092541990804727404022853756833030733565160498125054220033334463121006080643699354287651043350938793508873459718093754250733 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanH0) - ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanP6) / (13 : Rat))) = N3.frac (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3380707275356835461245327371135026705328926557117179866365777094019125700437004575030786809461271188743406074585882769 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (40092541990804727404022853756833030733565160498125054220033334463121006080643699354287651043350938793508873459718093754250733 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (51886050858016146514926058219271789335156718935520299778124472235527617493951306322680463206062219594114835840243430384773044344488766445933 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanH0) + ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanP6) / (13 : Rat))) = N3.frac (51886050858016146514926058219271789335156718935520299778124472235527617493951306322680463206062219594114835840243430384773044344488766445933) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((123027167137 : Int) * 34359738368 - (3844598973 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082F01AtanUp - q11EdgeS005G029082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((51886050858016146514926058219271789335156718935520299778124472235527617493951306322680463206062219594114835840243430384773044344488766445933 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanH0) + ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F01AtanUp - q11EdgeS005G029082F01AtanDown)) = N3.frac (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082F01AtanSeries.lo = N3.frac (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_75eed83482f7242a
  have hBridge52 : q11EdgeS005G029082F01AtanSeries.hi = N3.frac (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a263740f3932e719
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanH0) - ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanP6) / (13 : Rat))) = q11EdgeS005G029082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanH0) + ((q11EdgeS005G029082F01AtanDown * q11EdgeS005G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F01AtanUp - q11EdgeS005G029082F01AtanDown)) = q11EdgeS005G029082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_77acd445123cf5e9 : q11EdgeS005G029082F01AtanShifted.lo = N3.frac (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef1cece4a4c54848 : q11EdgeS005G029082F01AtanShifted.hi = N3.frac (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanShifted_exact : atanS q11EdgeS005G029082F01AtanReduced = q11EdgeS005G029082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082F01AtanReduced q11EdgeS005G029082F01AtanRatio q11EdgeS005G029082F01AtanIndex q11EdgeS005G029082F01AtanSeries q11EdgeS005G029082F01AtanShifted
    q11EdgeS005G029082F01AtanIndex_exact q11EdgeS005G029082F01AtanRatio_exact q11EdgeS005G029082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F01AtanSeries.lo = N3.frac (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_75eed83482f7242a
  have hBridge9 : q11EdgeS005G029082F01AtanSeries.hi = N3.frac (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a263740f3932e719
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (51886050857985275257593138579170691737763957501855454604540915943778191826414703147998367557559418102811455617372428552209061412297993381523 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G029082F01AtanSeries.lo) = N3.frac (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (51886050858439645410771843081704344358094833374475968954218709355850134898155901648778093706651668809890935040328191218844755308752805009773 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G029082F01AtanSeries.hi) = N3.frac (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082F01AtanShifted.lo = N3.frac (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_77acd445123cf5e9
  have hBridge21 : q11EdgeS005G029082F01AtanShifted.hi = N3.frac (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ef1cece4a4c54848
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G029082F01AtanSeries.lo) = q11EdgeS005G029082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G029082F01AtanSeries.hi) = q11EdgeS005G029082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1ae60f85f5120d8d : q11EdgeS005G029082F01AtanPositive.lo = N3.frac (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd2c37ef2669cfae : q11EdgeS005G029082F01AtanPositive.hi = N3.frac (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F01AtanPositive_exact : atanP q11EdgeS005G029082F01AtanMagnitude = q11EdgeS005G029082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082F01AtanMagnitude q11EdgeS005G029082F01AtanReduced q11EdgeS005G029082F01AtanShifted q11EdgeS005G029082F01AtanPositive
    q11EdgeS005G029082F01AtanReduced_exact q11EdgeS005G029082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F01AtanMagnitude = N3.frac (2917082384866220261) (1086050648250000000) := by simp only [q11EdgeS005G029082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1086050648250000000 < (2917082384866220261 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082F01AtanShifted.lo = N3.frac (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_77acd445123cf5e9
  have hBridge24 : q11EdgeS005G029082F01AtanShifted.hi = N3.frac (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ef1cece4a4c54848
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (15827025966312981684946415464679285894924781288821057699676679623484322805159778912323536020456411571100592402999128968004091432560828034303365654176562141 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F01AtanShifted.hi) = N3.frac (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (15827025966269649570334790897342332939959770313823417395163279830365522646085122782182669201440318774939049368215356151544684799170545560099046728855487523 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F01AtanShifted.lo) = N3.frac (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082F01AtanPositive.lo = N3.frac (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1ae60f85f5120d8d
  have hBridge46 : q11EdgeS005G029082F01AtanPositive.hi = N3.frac (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fd2c37ef2669cfae
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F01AtanShifted.hi) = q11EdgeS005G029082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F01AtanShifted.lo) = q11EdgeS005G029082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082F01AtanValue_exact : atanI q11EdgeS005G029082F01AtanArgument = q11EdgeS005G029082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082F01AtanArgument q11EdgeS005G029082F01AtanMagnitude q11EdgeS005G029082F01AtanPositive q11EdgeS005G029082F01AtanValue
    q11EdgeS005G029082F01AtanMagnitude_exact q11EdgeS005G029082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F01AtanArgument = N3.frac (2917082384866220261) (1086050648250000000) := by simp only [q11EdgeS005G029082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1086050648250000000 ≤ (2917082384866220261 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G029082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F01AtanPositive.lo = N3.frac (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1ae60f85f5120d8d
  have hBridge10 : q11EdgeS005G029082F01AtanPositive.hi = N3.frac (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fd2c37ef2669cfae
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1335234378749 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18786134028502170725978107249460331557971493682458755282149320228469620168159338122397332276052237850880087048710138439099893887393869054127209280809467904 rfl
  have hInt13 : (53927448758670155166217471595453223380053991316331399251531288114392004091838833511003661287350379240062676238773975131129881204976816154780976544365446179 : Int) * 1099511627776 < ((1335234378749 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25620943792536800065029774323775297036266482516760322985781080734654154697655561856210897812111661631927730586047701167312956224315314945872790719190532095 rfl
  have hBridge14 : (rdn q11EdgeS005G029082F01AtanPositive.lo) = N3.frac (1335234378749) 1099511627776 := root129_rdn_cert (1335234378749 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1335234378751 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22023220323197214118345420635501112070262555211958042275729097949601253969188709762189966495904698411190452586922911811582352794640697016389287642390331391 rfl
  have hInt17 : (53927448758713487281051131551895371188974041699195217699015877788506899642253141645960146980695546536117260423998567445003326926540887827017359720245066717 : Int) * 1099511627776 ≤ (1335234378751 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22383857497841756672662460937734516523975420987261035992201303013522520896626190216418263592259201071617365047834927794830497317068486983610712357609668608 rfl
  have hBridge18 : (rup q11EdgeS005G029082F01AtanPositive.hi) = N3.frac (1335234378751) 1099511627776 := root129_rup_cert (1335234378751 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G029082F01AtanValue.lo = N3.frac (1335234378749) (1099511627776) := by simp only [q11EdgeS005G029082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G029082F01AtanValue.hi = N3.frac (1335234378751) (1099511627776) := by simp only [q11EdgeS005G029082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1335234378749 : Int) * 1099511627776 = (1335234378749 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G029082F01AtanPositive.lo) = q11EdgeS005G029082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1335234378751 : Int) * 1099511627776 = (1335234378751 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G029082F01AtanPositive.hi) = q11EdgeS005G029082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G029082F01 : EV := ⟨⟨((-111638348649 : Rat) / 1099511627776), ((-111638348631 : Rat) / 1099511627776)⟩, ⟨((528747818931 : Rat) / 1099511627776), ((1057495637883 : Rat) / 2199023255552)⟩, ⟨((1335234378749 : Rat) / 1099511627776), ((1335234378751 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082F01AtU_exact : edge q11EdgeS005G029082F01U q11EdgeS005G029082Y = q11EdgeS005G029082F01 := by
  refine q11Edge082_exact q11EdgeS005G029082F01U q11EdgeS005G029082Y q11EdgeS005G029082F01LogArgument q11EdgeS005G029082F01AtanArgument q11EdgeS005G029082F01LogValue q11EdgeS005G029082F01AtanValue q11EdgeS005G029082F01
    q11EdgeS005G029082F01LogArgument_exact q11EdgeS005G029082F01AtanArgument_exact q11EdgeS005G029082F01LogValue_exact q11EdgeS005G029082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F01U = N3.frac (2917082384866220261) (1924364635402445000) := by simp only [q11EdgeS005G029082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1924364635402445000 ≤ (2917082384866220261 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G029082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082F01LogValue.lo = N3.frac (528747818931) (549755813888) := by simp only [q11EdgeS005G029082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082F01LogValue.hi = N3.frac (1057495637883) (1099511627776) := by simp only [q11EdgeS005G029082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (528747818931 : Int) * (1099511627776 : Int) = (528747818931 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.lo) = N3.frac (528747818931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1057495637883 : Int) * (2199023255552 : Int) = (1057495637883 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.hi) = N3.frac (1057495637883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082F01AtanValue.lo = N3.frac (1335234378749) (1099511627776) := by simp only [q11EdgeS005G029082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082F01AtanValue.hi = N3.frac (1335234378751) (1099511627776) := by simp only [q11EdgeS005G029082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((528747818931 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-570763808845 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.lo) - (1 : Rat)) = N3.frac (-570763808845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2917082384866220261 : Int) * (-570763808845 : Int) * (423172258541182211760062464000 : Int) = (-332993010540180012389414001709 : Int) * 1924364635402445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.lo) - (1 : Rat))) = N3.frac (-332993010540180012389414001709) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (1335234378749 : Int) * (26448266158823888235003904 : Int) = (18126652032575468425490625 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.lo) = N3.frac (18126652032575468425490625) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-332993010540180012389414001709 : Int) * 26448266158823888235003904 + (18126652032575468425490625 : Int) * 423172258541182211760062464000) * (423172258541182211760062464000 : Int) = (-42966578018972517581564001709 : Int) * 423172258541182211760062464000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.lo)) = N3.frac (-42966578018972517581564001709) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1057495637883 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1141527617669 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1141527617669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2917082384866220261 : Int) * (-1141527617669 : Int) * (4231722585411822117600624640000 : Int) = (-3329930105340541393811949391609 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.hi) - (1 : Rat))) = N3.frac (-3329930105340541393811949391609) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (1335234378751 : Int) * (26448266158823888235003904 : Int) = (18126652032602619691696875 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.hi) = N3.frac (18126652032602619691696875) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3329930105340541393811949391609 : Int) * 26448266158823888235003904 + (18126652032602619691696875 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (-429665780124122243140449391609 : Int) * 4231722585411822117600624640000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.hi)) = N3.frac (-429665780124122243140449391609) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (423172258541182211760062464000 : Nat) := by decide +kernel
  have hInt79 : (-111638348649 : Int) * 423172258541182211760062464000 ≤ (-42966578018972517581564001709 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-42966578018972517581564001709 : Int) * 1099511627776 < ((-111638348649 : Int)+1) * 423172258541182211760062464000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.lo))) = N3.frac (-111638348649) 1099511627776 := root129_rdn_cert (-111638348649 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt83 : ((-111638348631 : Int)-1) * 4231722585411822117600624640000 < (-429665780124122243140449391609 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-429665780124122243140449391609 : Int) * 1099511627776 ≤ (-111638348631 : Int) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.hi))) = N3.frac (-111638348631) 1099511627776 := root129_rup_cert (-111638348631 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082F01.g.lo = N3.frac (-111638348649) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-111638348649 : Int) * 1099511627776 = (-111638348649 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.lo))) = q11EdgeS005G029082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082F01.g.hi = N3.frac (-111638348631) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-111638348631 : Int) * 1099511627776 = (-111638348631 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F01AtanValue.hi))) = q11EdgeS005G029082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082F01.l.lo = N3.frac (528747818931) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (528747818931 : Int) * 1099511627776 = (528747818931 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.lo) = q11EdgeS005G029082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082F01.l.hi = N3.frac (1057495637883) (2199023255552) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1057495637883 : Int) * 2199023255552 = (1057495637883 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F01LogValue.hi) = q11EdgeS005G029082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082F01.a.lo = N3.frac (1335234378749) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1335234378749 : Int) * 1099511627776 = (1335234378749 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082F01AtanValue.lo = q11EdgeS005G029082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082F01.a.hi = N3.frac (1335234378751) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1335234378751 : Int) * 1099511627776 = (1335234378751 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082F01AtanValue.hi = q11EdgeS005G029082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082F01_exact : edge (q11EdgeS005G029082X + frequencyEdge 1) q11EdgeS005G029082Y = q11EdgeS005G029082F01 := by
  rw [q11EdgeS005G029082F01U_exact]
  exact q11EdgeS005G029082F01AtU_exact

end Li2Lean.P0.Q11Data
end
