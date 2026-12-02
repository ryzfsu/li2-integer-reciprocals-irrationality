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

def q11EdgeS005G029082F04U : Rat := ((8690176291073555261 : Rat) / 1924364635402445000)
def q11EdgeS005G029082F04LogArgument : Rat := ((76698669980501178279508944278420778121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082F04AtanArgument : Rat := ((8690176291073555261 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082F04U_exact : q11EdgeS005G029082X + frequencyEdge 4 = q11EdgeS005G029082F04U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 2 + (9 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (8690176291073555261 : Int) * 1924364635402445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X + frequencyEdge 4) = N3.frac (8690176291073555261) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082F04U = N3.frac (8690176291073555261) (1924364635402445000) := by simp only [q11EdgeS005G029082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8690176291073555261 : Int) * 1924364635402445000 = (8690176291073555261 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X + frequencyEdge 4) = q11EdgeS005G029082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082F04LogArgument_exact : q11EdgeS005G029082F04U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082F04LogArgument := by
  have hBridge1 : q11EdgeS005G029082F04U = N3.frac (8690176291073555261) (1924364635402445000) := by simp only [q11EdgeS005G029082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8690176291073555261 : Int) * (8690176291073555261 : Int) * (3703179249987585076227111978025000000 : Int) = (75519163969936933051446444278420778121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04U * q11EdgeS005G029082F04U) = N3.frac (75519163969936933051446444278420778121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04U ^ 2) = (q11EdgeS005G029082F04U * q11EdgeS005G029082F04U) := pow_two q11EdgeS005G029082F04U
  have hBridge8 : (q11EdgeS005G029082F04U ^ 2) = N3.frac (75519163969936933051446444278420778121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((75519163969936933051446444278420778121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (76698669980501178279508944278420778121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082F04U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (76698669980501178279508944278420778121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082F04LogArgument = N3.frac (76698669980501178279508944278420778121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76698669980501178279508944278420778121 : Int) * 3703179249987585076227111978025000000 = (76698669980501178279508944278420778121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082F04U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082F04AtanArgument_exact : q11EdgeS005G029082F04U / q11EdgeS005G029082Y = q11EdgeS005G029082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G029082F04U = N3.frac (8690176291073555261) (1924364635402445000) := by simp only [q11EdgeS005G029082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8690176291073555261 : Int) * 384872927080489 * (1086050648250000000 : Int) = (8690176291073555261 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F04U / q11EdgeS005G029082Y) = N3.frac (8690176291073555261) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082F04AtanArgument = N3.frac (8690176291073555261) (1086050648250000000) := by simp only [q11EdgeS005G029082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8690176291073555261 : Int) * 1086050648250000000 = (8690176291073555261 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F04U / q11EdgeS005G029082Y) = q11EdgeS005G029082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082F04LogK : Int := 4
def q11EdgeS005G029082F04LogDown : Rat := ((1423288507415 : Rat) / 1099511627776)
def q11EdgeS005G029082F04LogUp : Rat := ((177911063427 : Rat) / 137438953472)
def q11EdgeS005G029082F04LogY : Rat := ((323776879639 : Rat) / 2522800135191)
theorem q11EdgeS005G029082F04LogK_exact : logRed q11EdgeS005G029082F04LogArgument = q11EdgeS005G029082F04LogK := by
  have hBridge1 : q11EdgeS005G029082F04LogArgument = N3.frac (76698669980501178279508944278420778121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1361717670223758149396262121287788281 : Int) * 76698669980501178279508944278420778121 + (-28203315892812670191963045360261182445 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082F04LogArgument.num = (76698669980501178279508944278420778121 : Int) ∧ q11EdgeS005G029082F04LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (1361717670223758149396262121287788281) (-28203315892812670191963045360261182445) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 76698669980501178279508944278420778121 := by decide +kernel
  have hInt6 : (76698669980501178279508944278420778121 : Nat) < 2 ^ (125 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 76698669980501178279508944278420778121 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (59250867999801361219633791648400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76698669980501178279508944278420778121 : Int) * 1 * (59250867999801361219633791648400000000 : Int) = (76698669980501178279508944278420778121 : Int) * 3703179249987585076227111978025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F04LogArgument / pow2z (4 : Int)) = N3.frac (76698669980501178279508944278420778121) (59250867999801361219633791648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (59250867999801361219633791648400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (76698669980501178279508944278420778121 : Int) * 3 ≤ (4 : Int) * 59250867999801361219633791648400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (59250867999801361219633791648400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 59250867999801361219633791648400000000 ≤ (76698669980501178279508944278420778121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 121 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 76698669980501178279508944278420778121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G029082F04LogDown_exact : rdn (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK) = q11EdgeS005G029082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogArgument = N3.frac (76698669980501178279508944278420778121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59250867999801361219633791648400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76698669980501178279508944278420778121 : Int) * 1 * (59250867999801361219633791648400000000 : Int) = (76698669980501178279508944278420778121 : Int) * 3703179249987585076227111978025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK) = N3.frac (76698669980501178279508944278420778121) (59250867999801361219633791648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (59250867999801361219633791648400000000 : Nat) := by decide +kernel
  have hInt17 : (1423288507415 : Int) * 59250867999801361219633791648400000000 ≤ (76698669980501178279508944278420778121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (76698669980501178279508944278420778121 : Int) * 1099511627776 < ((1423288507415 : Int)+1) * 59250867999801361219633791648400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK)) = N3.frac (1423288507415) 1099511627776 := root129_rdn_cert (1423288507415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F04LogDown = N3.frac (1423288507415) (1099511627776) := by simp only [q11EdgeS005G029082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423288507415 : Int) * 1099511627776 = (1423288507415 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK)) = q11EdgeS005G029082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F04LogUp_exact : rup (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK) = q11EdgeS005G029082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogArgument = N3.frac (76698669980501178279508944278420778121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59250867999801361219633791648400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76698669980501178279508944278420778121 : Int) * 1 * (59250867999801361219633791648400000000 : Int) = (76698669980501178279508944278420778121 : Int) * 3703179249987585076227111978025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK) = N3.frac (76698669980501178279508944278420778121) (59250867999801361219633791648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (59250867999801361219633791648400000000 : Nat) := by decide +kernel
  have hInt17 : ((1423288507416 : Int)-1) * 59250867999801361219633791648400000000 < (76698669980501178279508944278420778121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (76698669980501178279508944278420778121 : Int) * 1099511627776 ≤ (1423288507416 : Int) * 59250867999801361219633791648400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK)) = N3.frac (1423288507416) 1099511627776 := root129_rup_cert (1423288507416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F04LogUp = N3.frac (177911063427) (137438953472) := by simp only [q11EdgeS005G029082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423288507416 : Int) * 137438953472 = (177911063427 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082F04LogArgument / pow2z q11EdgeS005G029082F04LogK)) = q11EdgeS005G029082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F04LogY_exact : logCoordinate q11EdgeS005G029082F04LogDown = q11EdgeS005G029082F04LogY := by
  have hBridge1 : q11EdgeS005G029082F04LogDown = N3.frac (1423288507415) (1099511627776) := by simp only [q11EdgeS005G029082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1423288507415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (323776879639 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082F04LogDown - (1 : Rat)) = N3.frac (323776879639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1423288507415 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2522800135191 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F04LogDown + (1 : Rat)) = N3.frac (2522800135191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (323776879639 : Int) * 1099511627776 * (2522800135191 : Int) = (323776879639 : Int) * 1099511627776 * (2522800135191 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082F04LogDown - (1 : Rat)) / (q11EdgeS005G029082F04LogDown + (1 : Rat))) = N3.frac (323776879639) (2522800135191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082F04LogDown = ((q11EdgeS005G029082F04LogDown - (1 : Rat)) / (q11EdgeS005G029082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082F04LogDown = N3.frac (323776879639) (2522800135191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (323776879639 : Int) * 2522800135191 = (323776879639 : Int) * 2522800135191 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082F04LogDown = q11EdgeS005G029082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082F04LogH0 : Rat := ((192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332 : Rat) / 191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685)
def q11EdgeS005G029082F04LogH1 : Rat := ((10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407 : Rat) / 30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885)
def q11EdgeS005G029082F04LogH2 : Rat := ((956563465362179654802133018078954152496250113558913934007108936260065359072 : Rat) / 4726487442033022050391085136091472716966919062829350451820771814086329015085)
def q11EdgeS005G029082F04LogH3 : Rat := ((21493502272191545756900216974371180596390430772091 : Rat) / 148526112080438302977980395782757156047753947745657)
def q11EdgeS005G029082F04LogH4 : Rat := ((2627896627904293113985340 : Rat) / 23336575247772335547557097)
def q11EdgeS005G029082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F04LogP1 : Rat := ((104831467788767492770321 : Rat) / 6364520522119727876606481)
def q11EdgeS005G029082F04LogP2 : Rat := ((10989636638747396400203446632992391003258443041 : Rat) / 40507121476483173539449198849842860740296531203361)
def q11EdgeS005G029082F04LogP3 : Rat := ((1152059739305106745065488174307636981571556284620828722295470273786161 : Rat) / 257808405929073930021331916514080330016377403427055479190223917131981582641)
def q11EdgeS005G029082F04LogP4 : Rat := ((120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681 : Rat) / 1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321)
def q11EdgeS005G029082F04LogP5 : Rat := ((12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601 : Rat) / 10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401)
def q11EdgeS005G029082F04LogP6 : Rat := ((1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921 : Rat) / 66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881)
theorem q11EdgeS005G029082F04LogH6_exact : hsum (q11EdgeS005G029082F04LogY ^ 2) 6 0 = q11EdgeS005G029082F04LogH6 := by
  have hBridge1 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge8 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082F04LogH5_exact : hsum (q11EdgeS005G029082F04LogY ^ 2) 5 1 = q11EdgeS005G029082F04LogH5 := by
  have hBridge1 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge8 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104831467788767492770321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6364520522119727876606481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH6)) = q11EdgeS005G029082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 5 0 q11EdgeS005G029082F04LogH6 q11EdgeS005G029082F04LogH5 q11EdgeS005G029082F04LogH6_exact hBridge32
theorem q11EdgeS005G029082F04LogH4_exact : hsum (q11EdgeS005G029082F04LogY ^ 2) 4 2 = q11EdgeS005G029082F04LogH4 := by
  have hBridge1 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge8 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogH4 = N3.frac (2627896627904293113985340) (23336575247772335547557097) := by simp only [q11EdgeS005G029082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70009725743317006642671291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104831467788767492770321 : Int) * (1 : Int) * (70009725743317006642671291 : Int) = (104831467788767492770321 : Int) * 6364520522119727876606481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH5) = N3.frac (104831467788767492770321) (70009725743317006642671291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70009725743317006642671291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23336575247772335547557097 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70009725743317006642671291 + (104831467788767492770321 : Int) * 9) * (23336575247772335547557097 : Int) = (2627896627904293113985340 : Int) * 9 * 70009725743317006642671291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH5)) = N3.frac (2627896627904293113985340) (23336575247772335547557097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23336575247772335547557097 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23336575247772335547557097 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2627896627904293113985340 : Int) * 23336575247772335547557097 = (2627896627904293113985340 : Int) * 23336575247772335547557097 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH5)) = q11EdgeS005G029082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 4 1 q11EdgeS005G029082F04LogH5 q11EdgeS005G029082F04LogH4 q11EdgeS005G029082F04LogH5_exact hBridge32
theorem q11EdgeS005G029082F04LogH3_exact : hsum (q11EdgeS005G029082F04LogY ^ 2) 3 3 = q11EdgeS005G029082F04LogH3 := by
  have hBridge1 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge8 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogH3 = N3.frac (21493502272191545756900216974371180596390430772091) (148526112080438302977980395782757156047753947745657) := by simp only [q11EdgeS005G029082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F04LogH4 = N3.frac (2627896627904293113985340) (23336575247772335547557097) := by simp only [q11EdgeS005G029082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23336575247772335547557097 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (148526112080438302977980395782757156047753947745657 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104831467788767492770321 : Int) * (2627896627904293113985340 : Int) * (148526112080438302977980395782757156047753947745657 : Int) = (275486260700359617188731862548729732425581094140 : Int) * 6364520522119727876606481 * 23336575247772335547557097 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH4) = N3.frac (275486260700359617188731862548729732425581094140) (148526112080438302977980395782757156047753947745657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (148526112080438302977980395782757156047753947745657 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (148526112080438302977980395782757156047753947745657 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 148526112080438302977980395782757156047753947745657 + (275486260700359617188731862548729732425581094140 : Int) * 7) * (148526112080438302977980395782757156047753947745657 : Int) = (21493502272191545756900216974371180596390430772091 : Int) * 7 * 148526112080438302977980395782757156047753947745657 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH4)) = N3.frac (21493502272191545756900216974371180596390430772091) (148526112080438302977980395782757156047753947745657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148526112080438302977980395782757156047753947745657 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (148526112080438302977980395782757156047753947745657 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21493502272191545756900216974371180596390430772091 : Int) * 148526112080438302977980395782757156047753947745657 = (21493502272191545756900216974371180596390430772091 : Int) * 148526112080438302977980395782757156047753947745657 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH4)) = q11EdgeS005G029082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 3 2 q11EdgeS005G029082F04LogH4 q11EdgeS005G029082F04LogH3 q11EdgeS005G029082F04LogH4_exact hBridge32
theorem q11EdgeS005G029082F04LogH2_exact : hsum (q11EdgeS005G029082F04LogY ^ 2) 2 4 = q11EdgeS005G029082F04LogH2 := by
  have hBridge1 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge8 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogH2 = N3.frac (956563465362179654802133018078954152496250113558913934007108936260065359072) (4726487442033022050391085136091472716966919062829350451820771814086329015085) := by simp only [q11EdgeS005G029082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F04LogH3 = N3.frac (21493502272191545756900216974371180596390430772091) (148526112080438302977980395782757156047753947745657) := by simp only [q11EdgeS005G029082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (148526112080438302977980395782757156047753947745657 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (945297488406604410078217027218294543393383812565870090364154362817265803017 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104831467788767492770321 : Int) * (21493502272191545756900216974371180596390430772091 : Int) * (945297488406604410078217027218294543393383812565870090364154362817265803017 : Int) = (2253195391115048944783198172131921820573260198608768728590914688559911211 : Int) * 6364520522119727876606481 * 148526112080438302977980395782757156047753947745657 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH3) = N3.frac (2253195391115048944783198172131921820573260198608768728590914688559911211) (945297488406604410078217027218294543393383812565870090364154362817265803017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (945297488406604410078217027218294543393383812565870090364154362817265803017 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4726487442033022050391085136091472716966919062829350451820771814086329015085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 945297488406604410078217027218294543393383812565870090364154362817265803017 + (2253195391115048944783198172131921820573260198608768728590914688559911211 : Int) * 5) * (4726487442033022050391085136091472716966919062829350451820771814086329015085 : Int) = (956563465362179654802133018078954152496250113558913934007108936260065359072 : Int) * 5 * 945297488406604410078217027218294543393383812565870090364154362817265803017 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH3)) = N3.frac (956563465362179654802133018078954152496250113558913934007108936260065359072) (4726487442033022050391085136091472716966919062829350451820771814086329015085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4726487442033022050391085136091472716966919062829350451820771814086329015085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4726487442033022050391085136091472716966919062829350451820771814086329015085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (956563465362179654802133018078954152496250113558913934007108936260065359072 : Int) * 4726487442033022050391085136091472716966919062829350451820771814086329015085 = (956563465362179654802133018078954152496250113558913934007108936260065359072 : Int) * 4726487442033022050391085136091472716966919062829350451820771814086329015085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH3)) = q11EdgeS005G029082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 2 3 q11EdgeS005G029082F04LogH3 q11EdgeS005G029082F04LogH2 q11EdgeS005G029082F04LogH3_exact hBridge32
theorem q11EdgeS005G029082F04LogH1_exact : hsum (q11EdgeS005G029082F04LogY ^ 2) 1 5 = q11EdgeS005G029082F04LogH1 := by
  have hBridge1 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge8 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogH1 = N3.frac (10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407) (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885) := by simp only [q11EdgeS005G029082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F04LogH2 = N3.frac (956563465362179654802133018078954152496250113558913934007108936260065359072) (4726487442033022050391085136091472716966919062829350451820771814086329015085) := by simp only [q11EdgeS005G029082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4726487442033022050391085136091472716966919062829350451820771814086329015085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104831467788767492770321 : Int) * (956563465362179654802133018078954152496250113558913934007108936260065359072 : Int) * (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) = (100277952107027145779877442187318096419284844870348321810350039914409111490329294544090694889702112 : Int) * 6364520522119727876606481 * 4726487442033022050391085136091472716966919062829350451820771814086329015085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH2) = N3.frac (100277952107027145779877442187318096419284844870348321810350039914409111490329294544090694889702112) (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 + (100277952107027145779877442187318096419284844870348321810350039914409111490329294544090694889702112 : Int) * 3) * (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) = (10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407 : Int) * 3 * 30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH2)) = N3.frac (10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407) (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407 : Int) * 30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 = (10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407 : Int) * 30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH2)) = q11EdgeS005G029082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 1 4 q11EdgeS005G029082F04LogH2 q11EdgeS005G029082F04LogH1 q11EdgeS005G029082F04LogH2_exact hBridge32
theorem q11EdgeS005G029082F04LogH0_exact : hsum (q11EdgeS005G029082F04LogY ^ 2) 0 6 = q11EdgeS005G029082F04LogH0 := by
  have hBridge1 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge8 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F04LogH0 = N3.frac (192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332) (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685) := by simp only [q11EdgeS005G029082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F04LogH1 = N3.frac (10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407) (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885) := by simp only [q11EdgeS005G029082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104831467788767492770321 : Int) * (10127553392893809327991341161117138034806515726545914715496535772191595221325151507398154000508957407 : Int) * (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) = (1061686287286170304682024120350680599748614905277438085478758452393494357397560155292036330462146162357996514280273822717647 : Int) * 6364520522119727876606481 * 30081826322360346546634391156789459815161692645026699181058557196831558329504466638562189916857765885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH1) = N3.frac (1061686287286170304682024120350680599748614905277438085478758452393494357397560155292036330462146162357996514280273822717647) (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 + (1061686287286170304682024120350680599748614905277438085478758452393494357397560155292036330462146162357996514280273822717647 : Int) * 1) * (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) = (192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332 : Int) * 1 * 191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH1)) = N3.frac (192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332) (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332 : Int) * 191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 = (192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332 : Int) * 191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F04LogY ^ 2) * q11EdgeS005G029082F04LogH1)) = q11EdgeS005G029082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 0 5 q11EdgeS005G029082F04LogH1 q11EdgeS005G029082F04LogH0 q11EdgeS005G029082F04LogH1_exact hBridge32
theorem q11EdgeS005G029082F04LogP0_exact : (q11EdgeS005G029082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F04LogP0 := by
  have hBridge1 : q11EdgeS005G029082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082F04LogP1_exact : (q11EdgeS005G029082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F04LogP1 := by
  have hBridge1 : q11EdgeS005G029082F04LogP1 = N3.frac (104831467788767492770321) (6364520522119727876606481) := by simp only [q11EdgeS005G029082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge10 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (104831467788767492770321 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 1 * 6364520522119727876606481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogP0 * (q11EdgeS005G029082F04LogY ^ 2)) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (104831467788767492770321 : Int) * 6364520522119727876606481 = (104831467788767492770321 : Int) * 6364520522119727876606481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F04LogP0 * (q11EdgeS005G029082F04LogY ^ 2)) = q11EdgeS005G029082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 0 q11EdgeS005G029082F04LogP0 q11EdgeS005G029082F04LogP1 q11EdgeS005G029082F04LogP0_exact hBridge19
theorem q11EdgeS005G029082F04LogP2_exact : (q11EdgeS005G029082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F04LogP2 := by
  have hBridge1 : q11EdgeS005G029082F04LogP2 = N3.frac (10989636638747396400203446632992391003258443041) (40507121476483173539449198849842860740296531203361) := by simp only [q11EdgeS005G029082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F04LogP1 = N3.frac (104831467788767492770321) (6364520522119727876606481) := by simp only [q11EdgeS005G029082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge10 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge9.trans hBridge8
  have hInt11 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40507121476483173539449198849842860740296531203361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104831467788767492770321 : Int) * (104831467788767492770321 : Int) * (40507121476483173539449198849842860740296531203361 : Int) = (10989636638747396400203446632992391003258443041 : Int) * 6364520522119727876606481 * 6364520522119727876606481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogP1 * (q11EdgeS005G029082F04LogY ^ 2)) = N3.frac (10989636638747396400203446632992391003258443041) (40507121476483173539449198849842860740296531203361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40507121476483173539449198849842860740296531203361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40507121476483173539449198849842860740296531203361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10989636638747396400203446632992391003258443041 : Int) * 40507121476483173539449198849842860740296531203361 = (10989636638747396400203446632992391003258443041 : Int) * 40507121476483173539449198849842860740296531203361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F04LogP1 * (q11EdgeS005G029082F04LogY ^ 2)) = q11EdgeS005G029082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 1 q11EdgeS005G029082F04LogP1 q11EdgeS005G029082F04LogP2 q11EdgeS005G029082F04LogP1_exact hBridge19
theorem q11EdgeS005G029082F04LogP3_exact : (q11EdgeS005G029082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F04LogP3 := by
  have hBridge1 : q11EdgeS005G029082F04LogP3 = N3.frac (1152059739305106745065488174307636981571556284620828722295470273786161) (257808405929073930021331916514080330016377403427055479190223917131981582641) := by simp only [q11EdgeS005G029082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F04LogP2 = N3.frac (10989636638747396400203446632992391003258443041) (40507121476483173539449198849842860740296531203361) := by simp only [q11EdgeS005G029082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge10 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge9.trans hBridge8
  have hInt11 : (40507121476483173539449198849842860740296531203361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (257808405929073930021331916514080330016377403427055479190223917131981582641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10989636638747396400203446632992391003258443041 : Int) * (104831467788767492770321 : Int) * (257808405929073930021331916514080330016377403427055479190223917131981582641 : Int) = (1152059739305106745065488174307636981571556284620828722295470273786161 : Int) * 40507121476483173539449198849842860740296531203361 * 6364520522119727876606481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogP2 * (q11EdgeS005G029082F04LogY ^ 2)) = N3.frac (1152059739305106745065488174307636981571556284620828722295470273786161) (257808405929073930021331916514080330016377403427055479190223917131981582641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257808405929073930021331916514080330016377403427055479190223917131981582641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (257808405929073930021331916514080330016377403427055479190223917131981582641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1152059739305106745065488174307636981571556284620828722295470273786161 : Int) * 257808405929073930021331916514080330016377403427055479190223917131981582641 = (1152059739305106745065488174307636981571556284620828722295470273786161 : Int) * 257808405929073930021331916514080330016377403427055479190223917131981582641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F04LogP2 * (q11EdgeS005G029082F04LogY ^ 2)) = q11EdgeS005G029082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 2 q11EdgeS005G029082F04LogP2 q11EdgeS005G029082F04LogP3 q11EdgeS005G029082F04LogP2_exact hBridge19
theorem q11EdgeS005G029082F04LogP4_exact : (q11EdgeS005G029082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F04LogP4 := by
  have hBridge1 : q11EdgeS005G029082F04LogP4 = N3.frac (120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681) (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321) := by simp only [q11EdgeS005G029082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F04LogP3 = N3.frac (1152059739305106745065488174307636981571556284620828722295470273786161) (257808405929073930021331916514080330016377403427055479190223917131981582641) := by simp only [q11EdgeS005G029082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge10 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge9.trans hBridge8
  have hInt11 : (257808405929073930021331916514080330016377403427055479190223917131981582641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1152059739305106745065488174307636981571556284620828722295470273786161 : Int) * (104831467788767492770321 : Int) * (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 : Int) = (120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681 : Int) * 257808405929073930021331916514080330016377403427055479190223917131981582641 * 6364520522119727876606481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogP3 * (q11EdgeS005G029082F04LogY ^ 2)) = N3.frac (120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681) (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681 : Int) * 1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 = (120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681 : Int) * 1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F04LogP3 * (q11EdgeS005G029082F04LogY ^ 2)) = q11EdgeS005G029082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 3 q11EdgeS005G029082F04LogP3 q11EdgeS005G029082F04LogP4 q11EdgeS005G029082F04LogP3_exact hBridge19
theorem q11EdgeS005G029082F04LogP5_exact : (q11EdgeS005G029082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F04LogP5 := by
  have hBridge1 : q11EdgeS005G029082F04LogP5 = N3.frac (12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601) (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401) := by simp only [q11EdgeS005G029082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F04LogP4 = N3.frac (120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681) (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321) := by simp only [q11EdgeS005G029082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge10 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge9.trans hBridge8
  have hInt11 : (1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (120772113451699172770128816922658910051483785111350910152361807227858874930419513051441327681 : Int) * (104831467788767492770321 : Int) * (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 : Int) = (12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601 : Int) * 1640826890310564357089148608552152353554274144274183591694103119827175908882061816648846722737696321 * 6364520522119727876606481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogP4 * (q11EdgeS005G029082F04LogY ^ 2)) = N3.frac (12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601) (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601 : Int) * 10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 = (12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601 : Int) * 10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F04LogP4 * (q11EdgeS005G029082F04LogY ^ 2)) = q11EdgeS005G029082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 4 q11EdgeS005G029082F04LogP4 q11EdgeS005G029082F04LogP5 q11EdgeS005G029082F04LogP4_exact hBridge19
theorem q11EdgeS005G029082F04LogP6_exact : (q11EdgeS005G029082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F04LogP6 := by
  have hBridge1 : q11EdgeS005G029082F04LogP6 = N3.frac (1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921) (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881) := by simp only [q11EdgeS005G029082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F04LogP5 = N3.frac (12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601) (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401) := by simp only [q11EdgeS005G029082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge10 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge9.trans hBridge8
  have hInt11 : (10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12660717921093175048048572507572316989789317553377664573773520730024354151108617492988391057949270760391881032555601 : Int) * (104831467788767492770321 : Int) * (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 : Int) = (1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921 : Int) * 10443076416627482523551321686735949048868866005829802469684403352885423512519997122598910502699281846594354056899024998456401 * 6364520522119727876606481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F04LogP5 * (q11EdgeS005G029082F04LogY ^ 2)) = N3.frac (1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921) (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921 : Int) * 66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 = (1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921 : Int) * 66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F04LogP5 * (q11EdgeS005G029082F04LogY ^ 2)) = q11EdgeS005G029082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04LogY ^ 2) 5 q11EdgeS005G029082F04LogP5 q11EdgeS005G029082F04LogP6 q11EdgeS005G029082F04LogP5_exact hBridge19
def q11EdgeS005G029082F04LogPositive : QI := ⟨((3332281820129 : Rat) / 1099511627776), ((1666140910071 : Rat) / 549755813888)⟩
theorem q11EdgeS005G029082F04LogPositive_exact : logPos q11EdgeS005G029082F04LogArgument q11EdgeS005G029082F04LogK = q11EdgeS005G029082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082F04LogArgument q11EdgeS005G029082F04LogK q11EdgeS005G029082F04LogDown q11EdgeS005G029082F04LogUp q11EdgeS005G029082F04LogY q11EdgeS005G029082F04LogH0 q11EdgeS005G029082F04LogP6 q11EdgeS005G029082F04LogPositive
    q11EdgeS005G029082F04LogDown_exact q11EdgeS005G029082F04LogUp_exact q11EdgeS005G029082F04LogY_exact q11EdgeS005G029082F04LogH0_exact q11EdgeS005G029082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F04LogDown = N3.frac (1423288507415) (1099511627776) := by simp only [q11EdgeS005G029082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F04LogUp = N3.frac (177911063427) (137438953472) := by simp only [q11EdgeS005G029082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F04LogY = N3.frac (323776879639) (2522800135191) := by simp only [q11EdgeS005G029082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082F04LogH0 = N3.frac (192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332) (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685) := by simp only [q11EdgeS005G029082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F04LogP6 = N3.frac (1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921) (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881) := by simp only [q11EdgeS005G029082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1423288507415 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2522800135191 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2522800135191 ≤ (323776879639 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (323776879639 : Int) * (192518087258790016569789588377176413162344491678823816696359486588626258753597507402938728879948980016587820890762398794418332 : Int) * (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 : Int) = (62332905566719754639691579199552400859134147849349175943583784098681478886818410312651704295454894183291571108021666961407302984979142148 : Int) * 2522800135191 * 191456400971503846265107564256825732562595876773546378610880728136232764396199947247646692549486833854229824376482124971700685 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0) = N3.frac (62332905566719754639691579199552400859134147849349175943583784098681478886818410312651704295454894183291571108021666961407302984979142148) (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (62332905566719754639691579199552400859134147849349175943583784098681478886818410312651704295454894183291571108021666961407302984979142148 : Int) * (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 : Int) = (124665811133439509279383158399104801718268295698698351887167568197362957773636820625303408590909788366583142216043333922814605969958284296 : Int) * 1 * 483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) = N3.frac (124665811133439509279383158399104801718268295698698351887167568197362957773636820625303408590909788366583142216043333922814605969958284296) (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (167678350375742101383213234294324187511115821734811645430129569109286915976889725570104572159087604330876575605417129133515986946179363933275975870448793503097271 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (323776879639 : Int) * (1327241642927750515267661813885342325794430083320155793163381405591388865753367233094659002142426201102269732586055552523752940201955117921 : Int) * (167678350375742101383213234294324187511115821734811645430129569109286915976889725570104572159087604330876575605417129133515986946179363933275975870448793503097271 : Int) = (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519 : Int) * 2522800135191 * 66465174167690161914940762189459174867583840261330544102026312594041418295479762480537499069582435236625009327273463282895676339079587750423112534881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) = N3.frac (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519) (167678350375742101383213234294324187511115821734811645430129569109286915976889725570104572159087604330876575605417129133515986946179363933275975870448793503097271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2522800135191 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (323776879639 : Int) * (323776879639 : Int) * (6364520522119727876606481 : Int) = (104831467788767492770321 : Int) * 2522800135191 * 2522800135191 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) = N3.frac (104831467788767492770321) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082F04LogY ^ 2) = (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogY) := pow_two q11EdgeS005G029082F04LogY
  have hBridge38 : (q11EdgeS005G029082F04LogY ^ 2) = N3.frac (104831467788767492770321) (6364520522119727876606481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6364520522119727876606481 - (104831467788767492770321 : Int) * 1) * (6364520522119727876606481 : Int) = (6259689054330960383836160 : Int) * 1 * 6364520522119727876606481 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2)) = N3.frac (6259689054330960383836160) (6364520522119727876606481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (167678350375742101383213234294324187511115821734811645430129569109286915976889725570104572159087604330876575605417129133515986946179363933275975870448793503097271 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6364520522119727876606481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (164916482058215823935493450419072550086008221191919922684815197923169159879594143987354293978611889912994626287828300721661064410384849619735890050157367588290560 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6259689054330960383836160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519 : Int) * 6364520522119727876606481 * (164916482058215823935493450419072550086008221191919922684815197923169159879594143987354293978611889912994626287828300721661064410384849619735890050157367588290560 : Int) = (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519 : Int) * 167678350375742101383213234294324187511115821734811645430129569109286915976889725570104572159087604330876575605417129133515986946179363933275975870448793503097271 * (6259689054330960383836160 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))) = N3.frac (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519) (164916482058215823935493450419072550086008221191919922684815197923169159879594143987354293978611889912994626287828300721661064410384849619735890050157367588290560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (164916482058215823935493450419072550086008221191919922684815197923169159879594143987354293978611889912994626287828300721661064410384849619735890050157367588290560 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519 : Int) * (82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 : Int) = (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519 : Int) * 1 * 164916482058215823935493450419072550086008221191919922684815197923169159879594143987354293978611889912994626287828300721661064410384849619735890050157367588290560 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2)))) = N3.frac (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519) (82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G029082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G029082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G029082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G029082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((177911063427 : Int) * 1099511627776 - (1423288507415 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082F04LogUp - q11EdgeS005G029082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1423288507415 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1423288507415 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1423288507415 : Int) = (1 : Int) * 1099511627776 * (1423288507415 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082F04LogUp - q11EdgeS005G029082F04LogDown) / q11EdgeS005G029082F04LogDown) = N3.frac (1) (1423288507415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((124665811133439509279383158399104801718268295698698351887167568197362957773636820625303408590909788366583142216043333922814605969958284296 : Int) * 82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 - (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519 : Int) * 483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835) * (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) = (234110764015657590558961710135876174789558836941541377224985365033486559128510602829056158895764119184144540130549031541113531905727041287609282500696744951467299 : Int) * 483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 * 82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) = N3.frac (234110764015657590558961710135876174789558836941541377224985365033486559128510602829056158895764119184144540130549031541113531905727041287609282500696744951467299) (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((234110764015657590558961710135876174789558836941541377224985365033486559128510602829056158895764119184144540130549031541113531905727041287609282500696744951467299 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080) * (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 : Int) = (262161392639068021337307202671941343108346583431933153326060553078191115338696839828393296988466232781218186902964250548904555171479124893018401200497378265334801924185182864819 : Int) * 907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) + ((q11EdgeS005G029082F04LogK : Rat) * L2.lo)) = N3.frac (262161392639068021337307202671941343108346583431933153326060553078191115338696839828393296988466232781218186902964250548904555171479124893018401200497378265334801924185182864819) (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((124665811133439509279383158399104801718268295698698351887167568197362957773636820625303408590909788366583142216043333922814605969958284296 : Int) * 82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 + (429730157674086894154837970983310901165055514143750823745788720420413754401872711688655865230416171249729596337228024839250798408340786567587668910519 : Int) * 483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835) * (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) = (234110764025111654027791621807282610151191676767172598536147883155893910977759705425897358552914548219213695898043082660532548452190558852592779805183673667498717 : Int) * 483006234254092207096189843533276677553444488794201980852038371725664535484176878403030144320449396905125556524173292159601445167187305835 * 82458241029107911967746725209536275043004110595959961342407598961584579939797071993677146989305944956497313143914150360830532205192424809867945025078683794145280 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) = N3.frac (234110764025111654027791621807282610151191676767172598536147883155893910977759705425897358552914548219213695898043082660532548452190558852592779805183673667498717) (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1423288507415 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((234110764025111654027791621807282610151191676767172598536147883155893910977759705425897358552914548219213695898043082660532548452190558852592779805183673667498717 : Int) * 1423288507415 + (1 : Int) * 907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080) * (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) = (234110764025748939192812429277458843982876626911524316333479606209618968929964143010927985231151849931236784119349073177282410459976688696628591152906223418946269 : Int) * 907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 * 1423288507415 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) + ((q11EdgeS005G029082F04LogUp - q11EdgeS005G029082F04LogDown) / q11EdgeS005G029082F04LogDown)) = N3.frac (234110764025748939192812429277458843982876626911524316333479606209618968929964143010927985231151849931236784119349073177282410459976688696628591152906223418946269) (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((234110764025748939192812429277458843982876626911524316333479606209618968929964143010927985231151849931236784119349073177282410459976688696628591152906223418946269 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080) * (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 : Int) = (262161392640030407338653684161777408145110599190371505454126274784806052939835858319774136131526802727012677569957344346040362240550119272528885139595540454733868809284924045901 : Int) * 907040651320187031645213977304899025473045216555559574766483588577430379337767791930448616882365394521470444583055653969135854257116672908547395275865521735598080 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) + ((q11EdgeS005G029082F04LogUp - q11EdgeS005G029082F04LogDown) / q11EdgeS005G029082F04LogDown)) + ((q11EdgeS005G029082F04LogK : Rat) * L2.hi)) = N3.frac (262161392640030407338653684161777408145110599190371505454126274784806052939835858319774136131526802727012677569957344346040362240550119272528885139595540454733868809284924045901) (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3332281820129 : Int) * 86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 ≤ (262161392639068021337307202671941343108346583431933153326060553078191115338696839828393296988466232781218186902964250548904555171479124893018401200497378265334801924185182864819 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (262161392639068021337307202671941343108346583431933153326060553078191115338696839828393296988466232781218186902964250548904555171479124893018401200497378265334801924185182864819 : Int) * 1099511627776 < ((3332281820129 : Int)+1) * 86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) + ((q11EdgeS005G029082F04LogK : Rat) * L2.lo))) = N3.frac (3332281820129) 1099511627776 := root129_rdn_cert (3332281820129 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3332281820142 : Int)-1) * 86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 < (262161392640030407338653684161777408145110599190371505454126274784806052939835858319774136131526802727012677569957344346040362240550119272528885139595540454733868809284924045901 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (262161392640030407338653684161777408145110599190371505454126274784806052939835858319774136131526802727012677569957344346040362240550119272528885139595540454733868809284924045901 : Int) * 1099511627776 ≤ (3332281820142 : Int) * 86502137310045912899514577608575727984718820243411977268837317331069028791214732354206906975018062069079441507630887410081468034469287196020831611239006208000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) + ((q11EdgeS005G029082F04LogUp - q11EdgeS005G029082F04LogDown) / q11EdgeS005G029082F04LogDown)) + ((q11EdgeS005G029082F04LogK : Rat) * L2.hi))) = N3.frac (3332281820142) 1099511627776 := root129_rup_cert (3332281820142 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082F04LogPositive.lo = N3.frac (3332281820129) (1099511627776) := by simp only [q11EdgeS005G029082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082F04LogPositive.hi = N3.frac (1666140910071) (549755813888) := by simp only [q11EdgeS005G029082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3332281820129 : Int) * 1099511627776 = (3332281820129 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) + ((q11EdgeS005G029082F04LogK : Rat) * L2.lo))) = q11EdgeS005G029082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3332281820142 : Int) * 549755813888 = (1666140910071 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F04LogY * q11EdgeS005G029082F04LogP6) / ((1 : Rat) - (q11EdgeS005G029082F04LogY ^ 2))))) + ((q11EdgeS005G029082F04LogUp - q11EdgeS005G029082F04LogDown) / q11EdgeS005G029082F04LogDown)) + ((q11EdgeS005G029082F04LogK : Rat) * L2.hi))) = q11EdgeS005G029082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082F04LogValue : QI := ⟨((3332281820129 : Rat) / 1099511627776), ((1666140910071 : Rat) / 549755813888)⟩
theorem q11EdgeS005G029082F04LogValue_exact : logI q11EdgeS005G029082F04LogArgument = q11EdgeS005G029082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082F04LogArgument q11EdgeS005G029082F04LogK q11EdgeS005G029082F04LogPositive q11EdgeS005G029082F04LogValue q11EdgeS005G029082F04LogK_exact q11EdgeS005G029082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F04LogArgument = N3.frac (76698669980501178279508944278420778121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (76698669980501178279508944278420778121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F04LogPositive.lo = N3.frac (3332281820129) (1099511627776) := by simp only [q11EdgeS005G029082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082F04LogPositive.hi = N3.frac (1666140910071) (549755813888) := by simp only [q11EdgeS005G029082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082F04LogValue.lo = N3.frac (3332281820129) (1099511627776) := by simp only [q11EdgeS005G029082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082F04LogValue.hi = N3.frac (1666140910071) (549755813888) := by simp only [q11EdgeS005G029082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3332281820129 : Int) * 1099511627776 = (3332281820129 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082F04LogPositive.lo = q11EdgeS005G029082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1666140910071 : Int) * 549755813888 = (1666140910071 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082F04LogPositive.hi = q11EdgeS005G029082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082F04AtanMagnitude : Rat := ((8690176291073555261 : Rat) / 1086050648250000000)
def q11EdgeS005G029082F04AtanReduced : Rat := ((1086050648250000000 : Rat) / 8690176291073555261)
def q11EdgeS005G029082F04AtanRatio : Rat := ((1086050648250000000 : Rat) / 8690176291073555261)
def q11EdgeS005G029082F04AtanDown : Rat := ((137410942667 : Rat) / 1099511627776)
def q11EdgeS005G029082F04AtanUp : Rat := ((34352735667 : Rat) / 274877906944)
def q11EdgeS005G029082F04AtanIndex : Nat := 0
theorem q11EdgeS005G029082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082F04AtanArgument = q11EdgeS005G029082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082F04AtanArgument = N3.frac (8690176291073555261) (1086050648250000000) := by simp only [q11EdgeS005G029082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1086050648250000000 ≤ (8690176291073555261 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G029082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082F04AtanMagnitude = N3.frac (8690176291073555261) (1086050648250000000) := by simp only [q11EdgeS005G029082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8690176291073555261 : Int) * 1086050648250000000 = (8690176291073555261 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F04AtanArgument = q11EdgeS005G029082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082F04AtanMagnitude = q11EdgeS005G029082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G029082F04AtanMagnitude = N3.frac (8690176291073555261) (1086050648250000000) := by simp only [q11EdgeS005G029082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1086050648250000000 < (8690176291073555261 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1086050648250000000 * (8690176291073555261 : Int) = (1086050648250000000 : Int) * 1 * (8690176291073555261 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082F04AtanMagnitude) = N3.frac (1086050648250000000) (8690176291073555261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082F04AtanReduced = N3.frac (1086050648250000000) (8690176291073555261) := by simp only [q11EdgeS005G029082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1086050648250000000 : Int) * 8690176291073555261 = (1086050648250000000 : Int) * 8690176291073555261 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082F04AtanMagnitude) = q11EdgeS005G029082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082F04AtanIndex_exact : atIdx q11EdgeS005G029082F04AtanReduced = q11EdgeS005G029082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G029082F04AtanReduced = N3.frac (1086050648250000000) (8690176291073555261) := by simp only [q11EdgeS005G029082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8690176291073555261 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (1086050648250000000 : Int) * 8 < (1 : Int) * 8690176291073555261 := by decide +kernel
  have hBridge13 : q11EdgeS005G029082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G029082F04AtanIndex]
theorem q11EdgeS005G029082F04AtanRatio_exact : (q11EdgeS005G029082F04AtanReduced - (q11EdgeS005G029082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082F04AtanReduced * ((q11EdgeS005G029082F04AtanIndex : Rat) / 4)) = q11EdgeS005G029082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G029082F04AtanReduced = N3.frac (1086050648250000000) (8690176291073555261) := by simp only [q11EdgeS005G029082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G029082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G029082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G029082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1086050648250000000 : Int) * 1 - (0 : Int) * 8690176291073555261) * (8690176291073555261 : Int) = (1086050648250000000 : Int) * 8690176291073555261 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082F04AtanReduced - ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1086050648250000000) (8690176291073555261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1086050648250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8690176291073555261 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F04AtanReduced * ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082F04AtanReduced * ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1086050648250000000 : Int) * 1 * (8690176291073555261 : Int) = (1086050648250000000 : Int) * 8690176291073555261 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082F04AtanReduced - ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F04AtanReduced * ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1086050648250000000) (8690176291073555261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082F04AtanRatio = N3.frac (1086050648250000000) (8690176291073555261) := by simp only [q11EdgeS005G029082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8690176291073555261 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1086050648250000000 : Int) * 8690176291073555261 = (1086050648250000000 : Int) * 8690176291073555261 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082F04AtanReduced - ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F04AtanReduced * ((q11EdgeS005G029082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082F04AtanDown_exact : rdn q11EdgeS005G029082F04AtanRatio = q11EdgeS005G029082F04AtanDown := by
  have hBridge1 : q11EdgeS005G029082F04AtanRatio = N3.frac (1086050648250000000) (8690176291073555261) := by simp only [q11EdgeS005G029082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8690176291073555261 : Nat) := by decide +kernel
  have hInt3 : (137410942667 : Int) * 8690176291073555261 ≤ (1086050648250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1086050648250000000 : Int) * 1099511627776 < ((137410942667 : Int)+1) * 8690176291073555261 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082F04AtanRatio) = N3.frac (137410942667) 1099511627776 := root129_rdn_cert (137410942667 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (137410942667 : Int) * 1099511627776 = (137410942667 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082F04AtanRatio) = q11EdgeS005G029082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082F04AtanUp_exact : rup q11EdgeS005G029082F04AtanRatio = q11EdgeS005G029082F04AtanUp := by
  have hBridge1 : q11EdgeS005G029082F04AtanRatio = N3.frac (1086050648250000000) (8690176291073555261) := by simp only [q11EdgeS005G029082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8690176291073555261 : Nat) := by decide +kernel
  have hInt3 : ((137410942668 : Int)-1) * 8690176291073555261 < (1086050648250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1086050648250000000 : Int) * 1099511627776 ≤ (137410942668 : Int) * 8690176291073555261 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082F04AtanRatio) = N3.frac (137410942668) 1099511627776 := root129_rup_cert (137410942668 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F04AtanUp = N3.frac (34352735667) (274877906944) := by simp only [q11EdgeS005G029082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (137410942668 : Int) * 274877906944 = (34352735667 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082F04AtanRatio) = q11EdgeS005G029082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082F04AtanH0 : Rat := ((8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G029082F04AtanH1 : Rat := ((2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G029082F04AtanH2 : Rat := ((1210928945171531062487037743973665697185995799316023129528518015042715500813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G029082F04AtanH3 : Rat := ((142953470426942387262909967343207446907798008943119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G029082F04AtanH4 : Rat := ((13128248111279218872111935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G029082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F04AtanP1 : Rat := ((18881767164633561072889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G029082F04AtanP2 : Rat := ((356521131259434108221329661266672260770806321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G029082F04AtanP3 : Rat := ((6731748989712394820263451911932001496638127945934130882862382931369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G029082F04AtanP4 : Rat := ((127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G029082F04AtanP5 : Rat := ((2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G029082F04AtanP6 : Rat := ((45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G029082F04AtanH6_exact : hsum (-q11EdgeS005G029082F04AtanDown ^ 2) 6 0 = q11EdgeS005G029082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge8 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (-18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082F04AtanH5_exact : hsum (-q11EdgeS005G029082F04AtanDown ^ 2) 5 1 = q11EdgeS005G029082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge8 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (-18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-18881767164633561072889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH6)) = q11EdgeS005G029082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F04AtanDown ^ 2) 5 0 q11EdgeS005G029082F04AtanH6 q11EdgeS005G029082F04AtanH5 q11EdgeS005G029082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46b17c42d4744ac2 : q11EdgeS005G029082F04AtanH4 = N3.frac (13128248111279218872111935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanH4_exact : hsum (-q11EdgeS005G029082F04AtanDown ^ 2) 4 2 = q11EdgeS005G029082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge8 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (-18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F04AtanH4 = N3.frac (13128248111279218872111935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46b17c42d4744ac2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18881767164633561072889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18881767164633561072889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH5) = N3.frac (-18881767164633561072889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18881767164633561072889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13128248111279218872111935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH5)) = N3.frac (13128248111279218872111935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13128248111279218872111935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13128248111279218872111935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH5)) = q11EdgeS005G029082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F04AtanDown ^ 2) 4 1 q11EdgeS005G029082F04AtanH5 q11EdgeS005G029082F04AtanH4 q11EdgeS005G029082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87f808bcf97d2b8f : q11EdgeS005G029082F04AtanH3 = N3.frac (142953470426942387262909967343207446907798008943119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanH3_exact : hsum (-q11EdgeS005G029082F04AtanDown ^ 2) 3 3 = q11EdgeS005G029082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge8 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (-18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F04AtanH3 = N3.frac (142953470426942387262909967343207446907798008943119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87f808bcf97d2b8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F04AtanH4 = N3.frac (13128248111279218872111935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46b17c42d4744ac2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18881767164633561072889 : Int) * (13128248111279218872111935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-247884524116714519893547299386367434019901830215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH4) = N3.frac (-247884524116714519893547299386367434019901830215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-247884524116714519893547299386367434019901830215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142953470426942387262909967343207446907798008943119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH4)) = N3.frac (142953470426942387262909967343207446907798008943119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142953470426942387262909967343207446907798008943119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142953470426942387262909967343207446907798008943119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH4)) = q11EdgeS005G029082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F04AtanDown ^ 2) 3 2 q11EdgeS005G029082F04AtanH4 q11EdgeS005G029082F04AtanH3 q11EdgeS005G029082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_409931da77872fd0 : q11EdgeS005G029082F04AtanH2 = N3.frac (1210928945171531062487037743973665697185995799316023129528518015042715500813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanH2_exact : hsum (-q11EdgeS005G029082F04AtanDown ^ 2) 2 4 = q11EdgeS005G029082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge8 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (-18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F04AtanH2 = N3.frac (1210928945171531062487037743973665697185995799316023129528518015042715500813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_409931da77872fd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F04AtanH3 = N3.frac (142953470426942387262909967343207446907798008943119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87f808bcf97d2b8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18881767164633561072889 : Int) * (142953470426942387262909967343207446907798008943119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2699214143977855582837484808235366856490108243756161689951016490614000791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH3) = N3.frac (-2699214143977855582837484808235366856490108243756161689951016490614000791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2699214143977855582837484808235366856490108243756161689951016490614000791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1210928945171531062487037743973665697185995799316023129528518015042715500813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH3)) = N3.frac (1210928945171531062487037743973665697185995799316023129528518015042715500813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1210928945171531062487037743973665697185995799316023129528518015042715500813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1210928945171531062487037743973665697185995799316023129528518015042715500813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH3)) = q11EdgeS005G029082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F04AtanDown ^ 2) 2 3 q11EdgeS005G029082F04AtanH3 q11EdgeS005G029082F04AtanH2 q11EdgeS005G029082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e910bb4625a7b46b : q11EdgeS005G029082F04AtanH1 = N3.frac (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanH1_exact : hsum (-q11EdgeS005G029082F04AtanDown ^ 2) 1 5 = q11EdgeS005G029082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge8 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (-18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F04AtanH1 = N3.frac (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e910bb4625a7b46b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F04AtanH2 = N3.frac (1210928945171531062487037743973665697185995799316023129528518015042715500813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_409931da77872fd0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18881767164633561072889 : Int) * (1210928945171531062487037743973665697185995799316023129528518015042715500813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-22864478395644169004969001725878677575567096417438594872996597004328830890977346178191075231758757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH2) = N3.frac (-22864478395644169004969001725878677575567096417438594872996597004328830890977346178191075231758757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-22864478395644169004969001725878677575567096417438594872996597004328830890977346178191075231758757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH2)) = N3.frac (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH2)) = q11EdgeS005G029082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F04AtanDown ^ 2) 1 4 q11EdgeS005G029082F04AtanH2 q11EdgeS005G029082F04AtanH1 q11EdgeS005G029082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_798048f04f052df3 : q11EdgeS005G029082F04AtanH0 = N3.frac (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanH0_exact : hsum (-q11EdgeS005G029082F04AtanDown ^ 2) 0 6 = q11EdgeS005G029082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge8 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (-18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F04AtanH0 = N3.frac (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_798048f04f052df3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F04AtanH1 = N3.frac (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e910bb4625a7b46b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18881767164633561072889 : Int) * (2444200548093006976161281068899954014790556626904495354415836460030334952385662489098330135179986523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-46150825652761892262110694997704876198295242051781367378166604232275590599346288228962854970367331066606883436632440674947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH1) = N3.frac (-46150825652761892262110694997704876198295242051781367378166604232275590599346288228962854970367331066606883436632440674947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-46150825652761892262110694997704876198295242051781367378166604232275590599346288228962854970367331066606883436632440674947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH1)) = N3.frac (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F04AtanDown ^ 2)) * q11EdgeS005G029082F04AtanH1)) = q11EdgeS005G029082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F04AtanDown ^ 2) 0 5 q11EdgeS005G029082F04AtanH1 q11EdgeS005G029082F04AtanH0 q11EdgeS005G029082F04AtanH1_exact hBridge33
theorem q11EdgeS005G029082F04AtanP0_exact : (q11EdgeS005G029082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G029082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d97616e24a887d0 : q11EdgeS005G029082F04AtanP1 = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanP1_exact : (q11EdgeS005G029082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G029082F04AtanP1 = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d97616e24a887d0
  have hBridge2 : q11EdgeS005G029082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge10 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18881767164633561072889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F04AtanP0 * (q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18881767164633561072889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18881767164633561072889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F04AtanP0 * (q11EdgeS005G029082F04AtanDown ^ 2)) = q11EdgeS005G029082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04AtanDown ^ 2) 0 q11EdgeS005G029082F04AtanP0 q11EdgeS005G029082F04AtanP1 q11EdgeS005G029082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8a4dbbb24eaa902a : q11EdgeS005G029082F04AtanP2 = N3.frac (356521131259434108221329661266672260770806321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanP2_exact : (q11EdgeS005G029082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G029082F04AtanP2 = N3.frac (356521131259434108221329661266672260770806321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a4dbbb24eaa902a
  have hBridge2 : q11EdgeS005G029082F04AtanP1 = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d97616e24a887d0
  have hBridge3 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge10 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18881767164633561072889 : Int) * (18881767164633561072889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (356521131259434108221329661266672260770806321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F04AtanP1 * (q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (356521131259434108221329661266672260770806321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (356521131259434108221329661266672260770806321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (356521131259434108221329661266672260770806321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F04AtanP1 * (q11EdgeS005G029082F04AtanDown ^ 2)) = q11EdgeS005G029082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04AtanDown ^ 2) 1 q11EdgeS005G029082F04AtanP1 q11EdgeS005G029082F04AtanP2 q11EdgeS005G029082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2766925e8e71c71d : q11EdgeS005G029082F04AtanP3 = N3.frac (6731748989712394820263451911932001496638127945934130882862382931369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanP3_exact : (q11EdgeS005G029082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G029082F04AtanP3 = N3.frac (6731748989712394820263451911932001496638127945934130882862382931369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2766925e8e71c71d
  have hBridge2 : q11EdgeS005G029082F04AtanP2 = N3.frac (356521131259434108221329661266672260770806321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a4dbbb24eaa902a
  have hBridge3 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge10 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (356521131259434108221329661266672260770806321 : Int) * (18881767164633561072889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6731748989712394820263451911932001496638127945934130882862382931369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F04AtanP2 * (q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (6731748989712394820263451911932001496638127945934130882862382931369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6731748989712394820263451911932001496638127945934130882862382931369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6731748989712394820263451911932001496638127945934130882862382931369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F04AtanP2 * (q11EdgeS005G029082F04AtanDown ^ 2)) = q11EdgeS005G029082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04AtanDown ^ 2) 2 q11EdgeS005G029082F04AtanP2 q11EdgeS005G029082F04AtanP3 q11EdgeS005G029082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66c333466a068fb4 : q11EdgeS005G029082F04AtanP4 = N3.frac (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanP4_exact : (q11EdgeS005G029082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G029082F04AtanP4 = N3.frac (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66c333466a068fb4
  have hBridge2 : q11EdgeS005G029082F04AtanP3 = N3.frac (6731748989712394820263451911932001496638127945934130882862382931369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2766925e8e71c71d
  have hBridge3 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge10 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6731748989712394820263451911932001496638127945934130882862382931369 : Int) * (18881767164633561072889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F04AtanP3 * (q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F04AtanP3 * (q11EdgeS005G029082F04AtanDown ^ 2)) = q11EdgeS005G029082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04AtanDown ^ 2) 3 q11EdgeS005G029082F04AtanP3 q11EdgeS005G029082F04AtanP4 q11EdgeS005G029082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_54738d3d84eb579f : q11EdgeS005G029082F04AtanP5 = N3.frac (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanP5_exact : (q11EdgeS005G029082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G029082F04AtanP5 = N3.frac (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54738d3d84eb579f
  have hBridge2 : q11EdgeS005G029082F04AtanP4 = N3.frac (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66c333466a068fb4
  have hBridge3 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge10 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127107317034506644433395754825878364570978957848993045878919754111787289880853304493555041 : Int) * (18881767164633561072889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F04AtanP4 * (q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F04AtanP4 * (q11EdgeS005G029082F04AtanDown ^ 2)) = q11EdgeS005G029082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04AtanDown ^ 2) 4 q11EdgeS005G029082F04AtanP4 q11EdgeS005G029082F04AtanP5 q11EdgeS005G029082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e38c5fc06784035a : q11EdgeS005G029082F04AtanP6 = N3.frac (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanP6_exact : (q11EdgeS005G029082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G029082F04AtanP6 = N3.frac (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e38c5fc06784035a
  have hBridge2 : q11EdgeS005G029082F04AtanP5 = N3.frac (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54738d3d84eb579f
  have hBridge3 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137410942667 : Int) * (137410942667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18881767164633561072889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F04AtanDown ^ 2) = (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanDown) := pow_two q11EdgeS005G029082F04AtanDown
  have hBridge10 : (q11EdgeS005G029082F04AtanDown ^ 2) = N3.frac (18881767164633561072889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2400010765166815661954739643970286095543352929687459078868783674774247634828245421705568295354231460561734383449 : Int) * (18881767164633561072889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F04AtanP5 * (q11EdgeS005G029082F04AtanDown ^ 2)) = N3.frac (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F04AtanP5 * (q11EdgeS005G029082F04AtanDown ^ 2)) = q11EdgeS005G029082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F04AtanDown ^ 2) 5 q11EdgeS005G029082F04AtanP5 q11EdgeS005G029082F04AtanP6 q11EdgeS005G029082F04AtanP5_exact hBridge19
def q11EdgeS005G029082F04AtanSeries : QI := ⟨((19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Rat) / (45045 * 2 ^ 520)), ((19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G029082F04AtanShifted : QI := ⟨((19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Rat) / (45045 * 2 ^ 520)), ((19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G029082F04AtanPositive : QI := ⟨((4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G029082F04AtanValue : QI := ⟨((1590406643657 : Rat) / 1099511627776), ((1590406643659 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_314d28cf309f5fd6 : q11EdgeS005G029082F04AtanSeries.lo = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43ea8f5d4923efd4 : q11EdgeS005G029082F04AtanSeries.hi = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanSeries_exact : atser q11EdgeS005G029082F04AtanRatio = q11EdgeS005G029082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082F04AtanRatio q11EdgeS005G029082F04AtanDown q11EdgeS005G029082F04AtanUp q11EdgeS005G029082F04AtanH0 q11EdgeS005G029082F04AtanP6 q11EdgeS005G029082F04AtanSeries
    q11EdgeS005G029082F04AtanDown_exact q11EdgeS005G029082F04AtanUp_exact q11EdgeS005G029082F04AtanH0_exact q11EdgeS005G029082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F04AtanDown = N3.frac (137410942667) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F04AtanUp = N3.frac (34352735667) (274877906944) := by simp only [q11EdgeS005G029082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F04AtanH0 = N3.frac (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_798048f04f052df3
  have hBridge7 : q11EdgeS005G029082F04AtanP6 = N3.frac (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e38c5fc06784035a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (137410942667 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (137410942667 : Int) * (8901345001918376370895649235992731268354135330101478104580068066181068419689008451162758294145310254858797607448937623872893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1223142207717793020514869584606739549144548281296933327120407563152964354258690634252804249442379949197329396217722739964057310518425631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanH0) = N3.frac (1223142207717793020514869584606739549144548281296933327120407563152964354258690634252804249442379949197329396217722739964057310518425631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (137410942667 : Int) * (45316444460493848343662164623534932178308724424564591061523453808428034357545047559683086167796163437960406994756643195232589364214161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6226975351633209941257154615901674204425313552929747588793299980945727430500128709093400814092659355916139096972490867717481024855986058680507387 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanP6) = N3.frac (6226975351633209941257154615901674204425313552929747588793299980945727430500128709093400814092659355916139096972490867717481024855986058680507387) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6226975351633209941257154615901674204425313552929747588793299980945727430500128709093400814092659355916139096972490867717481024855986058680507387 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6226975351633209941257154615901674204425313552929747588793299980945727430500128709093400814092659355916139096972490867717481024855986058680507387 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanP6) / (13 : Rat)) = N3.frac (6226975351633209941257154615901674204425313552929747588793299980945727430500128709093400814092659355916139096972490867717481024855986058680507387) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1223142207717793020514869584606739549144548281296933327120407563152964354258690634252804249442379949197329396217722739964057310518425631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6226975351633209941257154615901674204425313552929747588793299980945727430500128709093400814092659355916139096972490867717481024855986058680507387 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanH0) - ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanP6) / (13 : Rat))) = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1223142207717793020514869584606739549144548281296933327120407563152964354258690634252804249442379949197329396217722739964057310518425631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6226975351633209941257154615901674204425313552929747588793299980945727430500128709093400814092659355916139096972490867717481024855986058680507387 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19222946547637815609985305630413471441820264285833756591981144685840564437540218437354205854835721692507496044332969202907328033586601143768568953463368879257683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanH0) + ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanP6) / (13 : Rat))) = N3.frac (19222946547637815609985305630413471441820264285833756591981144685840564437540218437354205854835721692507496044332969202907328033586601143768568953463368879257683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((34352735667 : Int) * 1099511627776 - (137410942667 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082F04AtanUp - q11EdgeS005G029082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19222946547637815609985305630413471441820264285833756591981144685840564437540218437354205854835721692507496044332969202907328033586601143768568953463368879257683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanH0) + ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F04AtanUp - q11EdgeS005G029082F04AtanDown)) = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082F04AtanSeries.lo = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_314d28cf309f5fd6
  have hBridge52 : q11EdgeS005G029082F04AtanSeries.hi = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43ea8f5d4923efd4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanH0) - ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanP6) / (13 : Rat))) = q11EdgeS005G029082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanH0) + ((q11EdgeS005G029082F04AtanDown * q11EdgeS005G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F04AtanUp - q11EdgeS005G029082F04AtanDown)) = q11EdgeS005G029082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fd010e5f7979415 : q11EdgeS005G029082F04AtanShifted.lo = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cccceb97b760194a : q11EdgeS005G029082F04AtanShifted.hi = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanShifted_exact : atanS q11EdgeS005G029082F04AtanReduced = q11EdgeS005G029082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082F04AtanReduced q11EdgeS005G029082F04AtanRatio q11EdgeS005G029082F04AtanIndex q11EdgeS005G029082F04AtanSeries q11EdgeS005G029082F04AtanShifted
    q11EdgeS005G029082F04AtanIndex_exact q11EdgeS005G029082F04AtanRatio_exact q11EdgeS005G029082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F04AtanSeries.lo = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_314d28cf309f5fd6
  have hBridge5 : q11EdgeS005G029082F04AtanSeries.hi = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43ea8f5d4923efd4
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G029082F04AtanSeries.lo) = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G029082F04AtanSeries.hi) = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G029082F04AtanShifted.lo = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fd010e5f7979415
  have hBridge17 : q11EdgeS005G029082F04AtanShifted.hi = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cccceb97b760194a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G029082F04AtanSeries.lo) = q11EdgeS005G029082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G029082F04AtanSeries.hi) = q11EdgeS005G029082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G029082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1480cc4a3b49a0c2 : q11EdgeS005G029082F04AtanPositive.lo = N3.frac (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_951eac5fdd4a403b : q11EdgeS005G029082F04AtanPositive.hi = N3.frac (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F04AtanPositive_exact : atanP q11EdgeS005G029082F04AtanMagnitude = q11EdgeS005G029082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082F04AtanMagnitude q11EdgeS005G029082F04AtanReduced q11EdgeS005G029082F04AtanShifted q11EdgeS005G029082F04AtanPositive
    q11EdgeS005G029082F04AtanReduced_exact q11EdgeS005G029082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F04AtanMagnitude = N3.frac (8690176291073555261) (1086050648250000000) := by simp only [q11EdgeS005G029082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1086050648250000000 < (8690176291073555261 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082F04AtanShifted.lo = N3.frac (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fd010e5f7979415
  have hBridge24 : q11EdgeS005G029082F04AtanShifted.hi = N3.frac (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cccceb97b760194a
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19222946547778434773434289500476055489036297462076202195317488311331015162786543307329342197194040880919991040173863607019691794914926597833042494274990720235603 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F04AtanShifted.hi) = N3.frac (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19222946547594662670798487485520559360332065683597089169059341535050226868672264546260839962881704424865833914996470358965308671873319000266316970076712963065773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F04AtanShifted.lo) = N3.frac (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082F04AtanPositive.lo = N3.frac (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1480cc4a3b49a0c2
  have hBridge46 : q11EdgeS005G029082F04AtanPositive.hi = N3.frac (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_951eac5fdd4a403b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F04AtanShifted.hi) = q11EdgeS005G029082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F04AtanShifted.lo) = q11EdgeS005G029082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082F04AtanValue_exact : atanI q11EdgeS005G029082F04AtanArgument = q11EdgeS005G029082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082F04AtanArgument q11EdgeS005G029082F04AtanMagnitude q11EdgeS005G029082F04AtanPositive q11EdgeS005G029082F04AtanValue
    q11EdgeS005G029082F04AtanMagnitude_exact q11EdgeS005G029082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F04AtanArgument = N3.frac (8690176291073555261) (1086050648250000000) := by simp only [q11EdgeS005G029082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1086050648250000000 ≤ (8690176291073555261 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G029082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F04AtanPositive.lo = N3.frac (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1480cc4a3b49a0c2
  have hBridge10 : q11EdgeS005G029082F04AtanPositive.hi = N3.frac (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_951eac5fdd4a403b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1590406643657 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1886945681272606808390477480187848187193785332534883757601814876755551373915286875787127154119052634439895070592538258581139363124397114725118695974013384640112748749737951232 rfl
  have hInt13 : (4265625987526769743251782722832676411336823882311604233328245241134636819608254125471646761035147283817385584922816933750597253863985325220164298129796804742171963347063968057 : Int) * 1099511627776 < ((1590406643657 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1062051917381027402304405117684135889038187486745313311243682316762255563265684430707210872057354420737338743137980609391064463297791035876624974531255453759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS005G029082F04AtanPositive.lo) = N3.frac (1590406643657) 1099511627776 := root129_rdn_cert (1590406643657 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1590406643659 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2791928424700033020390943540455291504269305152310777505977181788063106541521649451926413052293217829506848399124931136697425998890737936915620233870288873145878453218101428223 rfl
  have hInt17 : (4265625987530274917953642464834342564581464825499616669621616461895328963516367848794820936603779505005431255865340533358575386186452761737735383565128070148230722898320780999 : Int) * 1099511627776 ≤ (1590406643659 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157069173953601190303939057416692571962667666969419562868315405454700395659321854567924973883189225670385414605587731274777827531450213686123436634979965254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS005G029082F04AtanPositive.hi) = N3.frac (1590406643659) 1099511627776 := root129_rup_cert (1590406643659 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G029082F04AtanValue.lo = N3.frac (1590406643657) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G029082F04AtanValue.hi = N3.frac (1590406643659) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1590406643657 : Int) * 1099511627776 = (1590406643657 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G029082F04AtanPositive.lo) = q11EdgeS005G029082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1590406643659 : Int) * 1099511627776 = (1590406643659 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G029082F04AtanPositive.hi) = q11EdgeS005G029082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G029082F04 : EV := ⟨⟨((216024889421 : Rat) / 68719476736), ((3456398230767 : Rat) / 1099511627776)⟩, ⟨((3332281820129 : Rat) / 2199023255552), ((1666140910071 : Rat) / 1099511627776)⟩, ⟨((1590406643657 : Rat) / 1099511627776), ((1590406643659 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082F04AtU_exact : edge q11EdgeS005G029082F04U q11EdgeS005G029082Y = q11EdgeS005G029082F04 := by
  refine q11Edge082_exact q11EdgeS005G029082F04U q11EdgeS005G029082Y q11EdgeS005G029082F04LogArgument q11EdgeS005G029082F04AtanArgument q11EdgeS005G029082F04LogValue q11EdgeS005G029082F04AtanValue q11EdgeS005G029082F04
    q11EdgeS005G029082F04LogArgument_exact q11EdgeS005G029082F04AtanArgument_exact q11EdgeS005G029082F04LogValue_exact q11EdgeS005G029082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F04U = N3.frac (8690176291073555261) (1924364635402445000) := by simp only [q11EdgeS005G029082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1924364635402445000 ≤ (8690176291073555261 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G029082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082F04LogValue.lo = N3.frac (3332281820129) (1099511627776) := by simp only [q11EdgeS005G029082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082F04LogValue.hi = N3.frac (1666140910071) (549755813888) := by simp only [q11EdgeS005G029082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3332281820129 : Int) * (2199023255552 : Int) = (3332281820129 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.lo) = N3.frac (3332281820129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1666140910071 : Int) * (1099511627776 : Int) = (1666140910071 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.hi) = N3.frac (1666140910071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082F04AtanValue.lo = N3.frac (1590406643657) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082F04AtanValue.hi = N3.frac (1590406643659) (1099511627776) := by simp only [q11EdgeS005G029082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3332281820129 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1133258564577 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.lo) - (1 : Rat)) = N3.frac (1133258564577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8690176291073555261 : Int) * (1133258564577 : Int) * (4231722585411822117600624640000 : Int) = (9848216709543094973404946589597 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.lo) - (1 : Rat))) = N3.frac (9848216709543094973404946589597) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (1590406643657 : Int) * (26448266158823888235003904 : Int) = (21590777079059895008128125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.lo) = N3.frac (21590777079059895008128125) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((9848216709543094973404946589597 : Int) * 26448266158823888235003904 + (21590777079059895008128125 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (13302741042192678174705446589597 : Int) * 4231722585411822117600624640000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.lo)) = N3.frac (13302741042192678174705446589597) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1666140910071 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (566629282295 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.hi) - (1 : Rat)) = N3.frac (566629282295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8690176291073555261 : Int) * (566629282295 : Int) * (423172258541182211760062464000 : Int) = (984821670965606726518890280799 : Int) * 1924364635402445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.hi) - (1 : Rat))) = N3.frac (984821670965606726518890280799) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (1590406643659 : Int) * (26448266158823888235003904 : Int) = (21590777079087046274334375 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.hi) = N3.frac (21590777079087046274334375) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((984821670965606726518890280799 : Int) * 26448266158823888235003904 + (21590777079087046274334375 : Int) * 423172258541182211760062464000) * (423172258541182211760062464000 : Int) = (1330274104230999466908240280799 : Int) * 423172258541182211760062464000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.hi)) = N3.frac (1330274104230999466908240280799) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt79 : (3456398230736 : Int) * 4231722585411822117600624640000 ≤ (13302741042192678174705446589597 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (13302741042192678174705446589597 : Int) * 1099511627776 < ((3456398230736 : Int)+1) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.lo))) = N3.frac (3456398230736) 1099511627776 := root129_rdn_cert (3456398230736 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (423172258541182211760062464000 : Nat) := by decide +kernel
  have hInt83 : ((3456398230767 : Int)-1) * 423172258541182211760062464000 < (1330274104230999466908240280799 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1330274104230999466908240280799 : Int) * 1099511627776 ≤ (3456398230767 : Int) * 423172258541182211760062464000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.hi))) = N3.frac (3456398230767) 1099511627776 := root129_rup_cert (3456398230767 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082F04.g.lo = N3.frac (216024889421) (68719476736) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3456398230736 : Int) * 68719476736 = (216024889421 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.lo))) = q11EdgeS005G029082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082F04.g.hi = N3.frac (3456398230767) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3456398230767 : Int) * 1099511627776 = (3456398230767 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F04AtanValue.hi))) = q11EdgeS005G029082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082F04.l.lo = N3.frac (3332281820129) (2199023255552) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3332281820129 : Int) * 2199023255552 = (3332281820129 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.lo) = q11EdgeS005G029082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082F04.l.hi = N3.frac (1666140910071) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1666140910071 : Int) * 1099511627776 = (1666140910071 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F04LogValue.hi) = q11EdgeS005G029082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082F04.a.lo = N3.frac (1590406643657) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1590406643657 : Int) * 1099511627776 = (1590406643657 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082F04AtanValue.lo = q11EdgeS005G029082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082F04.a.hi = N3.frac (1590406643659) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1590406643659 : Int) * 1099511627776 = (1590406643659 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082F04AtanValue.hi = q11EdgeS005G029082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082F04_exact : edge (q11EdgeS005G029082X + frequencyEdge 4) q11EdgeS005G029082Y = q11EdgeS005G029082F04 := by
  rw [q11EdgeS005G029082F04U_exact]
  exact q11EdgeS005G029082F04AtU_exact

end Li2Lean.P0.Q11Data
end
