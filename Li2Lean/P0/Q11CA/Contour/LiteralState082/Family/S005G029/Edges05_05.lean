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

def q11EdgeS005G029082P05U : Rat := ((-826641812107293307 : Rat) / 962182317701222500)
def q11EdgeS005G029082P05LogArgument : Rat := ((978213188165090918455041421726996249 : Rat) / 925794812496896269056777994506250000)
def q11EdgeS005G029082P05AtanArgument : Rat := ((-826641812107293307 : Rat) / 543025324125000000)
theorem q11EdgeS005G029082P05U_exact : q11EdgeS005G029082X - pinnedEdge 5 = q11EdgeS005G029082P05U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (28 : Int) * 1924364635402445000) * (962182317701222500 : Int) = (-826641812107293307 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 5) = N3.frac (-826641812107293307) (962182317701222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P05U = N3.frac (-826641812107293307) (962182317701222500) := by simp only [q11EdgeS005G029082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-826641812107293307 : Int) * 962182317701222500 = (-826641812107293307 : Int) * 962182317701222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 5) = q11EdgeS005G029082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P05LogArgument_exact : q11EdgeS005G029082P05U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P05LogArgument := by
  have hBridge1 : q11EdgeS005G029082P05U = N3.frac (-826641812107293307) (962182317701222500) := by simp only [q11EdgeS005G029082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-826641812107293307 : Int) * (-826641812107293307 : Int) * (925794812496896269056777994506250000 : Int) = (683336685524029611439416421726996249 : Int) * 962182317701222500 * 962182317701222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05U * q11EdgeS005G029082P05U) = N3.frac (683336685524029611439416421726996249) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05U ^ 2) = (q11EdgeS005G029082P05U * q11EdgeS005G029082P05U) := pow_two q11EdgeS005G029082P05U
  have hBridge8 : (q11EdgeS005G029082P05U ^ 2) = N3.frac (683336685524029611439416421726996249) (925794812496896269056777994506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217210129650000 : Int) * (217210129650000 : Int) * (148127169999503403049084479121 : Int) = (47180240422569809122500000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge14 : (q11EdgeS005G029082Y * q11EdgeS005G029082Y) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G029082Y ^ 2) = (q11EdgeS005G029082Y * q11EdgeS005G029082Y) := pow_two q11EdgeS005G029082Y
  have hBridge16 : (q11EdgeS005G029082Y ^ 2) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := hBridge15.trans hBridge14
  have hInt17 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((683336685524029611439416421726996249 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 925794812496896269056777994506250000) * (925794812496896269056777994506250000 : Int) = (978213188165090918455041421726996249 : Int) * 925794812496896269056777994506250000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P05U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P05LogArgument = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (978213188165090918455041421726996249 : Int) * 925794812496896269056777994506250000 = (978213188165090918455041421726996249 : Int) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P05U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P05AtanArgument_exact : q11EdgeS005G029082P05U / q11EdgeS005G029082Y = q11EdgeS005G029082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P05U = N3.frac (-826641812107293307) (962182317701222500) := by simp only [q11EdgeS005G029082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-826641812107293307 : Int) * 384872927080489 * (543025324125000000 : Int) = (-826641812107293307 : Int) * 962182317701222500 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P05U / q11EdgeS005G029082Y) = N3.frac (-826641812107293307) (543025324125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P05AtanArgument = N3.frac (-826641812107293307) (543025324125000000) := by simp only [q11EdgeS005G029082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-826641812107293307 : Int) * 543025324125000000 = (-826641812107293307 : Int) * 543025324125000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P05U / q11EdgeS005G029082Y) = q11EdgeS005G029082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P05LogK : Int := 0
def q11EdgeS005G029082P05LogDown : Rat := ((1161765825767 : Rat) / 1099511627776)
def q11EdgeS005G029082P05LogUp : Rat := ((145220728221 : Rat) / 137438953472)
def q11EdgeS005G029082P05LogY : Rat := ((62254197991 : Rat) / 2261277453543)
theorem q11EdgeS005G029082P05LogK_exact : logRed q11EdgeS005G029082P05LogArgument = q11EdgeS005G029082P05LogK := by
  have hBridge1 : q11EdgeS005G029082P05LogArgument = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (925794812496896269056777994506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-207118208901563865450268058075433751 : Int) * 978213188165090918455041421726996249 + (218845213563260637740011539695777444 : Int) * 925794812496896269056777994506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P05LogArgument.num = (978213188165090918455041421726996249 : Int) ∧ q11EdgeS005G029082P05LogArgument.den = (925794812496896269056777994506250000 : Nat) := N3.canonical hInt2 (-207118208901563865450268058075433751) (218845213563260637740011539695777444) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 978213188165090918455041421726996249 := by decide +kernel
  have hInt6 : (978213188165090918455041421726996249 : Nat) < 2 ^ (119 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 978213188165090918455041421726996249 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 925794812496896269056777994506250000 := by decide +kernel
  have hInt9 : (925794812496896269056777994506250000 : Nat) < 2 ^ (119 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 925794812496896269056777994506250000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (978213188165090918455041421726996249 : Int) * 1 * (925794812496896269056777994506250000 : Int) = (978213188165090918455041421726996249 : Int) * 925794812496896269056777994506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P05LogArgument / pow2z (0 : Int)) = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (925794812496896269056777994506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (978213188165090918455041421726996249 : Int) * 3 ≤ (4 : Int) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (925794812496896269056777994506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 925794812496896269056777994506250000 ≤ (978213188165090918455041421726996249 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (119 : Int) - 119 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 978213188165090918455041421726996249 : Int) - (Nat.log2 925794812496896269056777994506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G029082P05LogDown_exact : rdn (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK) = q11EdgeS005G029082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogArgument = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (978213188165090918455041421726996249 : Int) * 1 * (925794812496896269056777994506250000 : Int) = (978213188165090918455041421726996249 : Int) * 925794812496896269056777994506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK) = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (925794812496896269056777994506250000 : Nat) := by decide +kernel
  have hInt17 : (1161765825767 : Int) * 925794812496896269056777994506250000 ≤ (978213188165090918455041421726996249 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (978213188165090918455041421726996249 : Int) * 1099511627776 < ((1161765825767 : Int)+1) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK)) = N3.frac (1161765825767) 1099511627776 := root129_rdn_cert (1161765825767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P05LogDown = N3.frac (1161765825767) (1099511627776) := by simp only [q11EdgeS005G029082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1161765825767 : Int) * 1099511627776 = (1161765825767 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK)) = q11EdgeS005G029082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P05LogUp_exact : rup (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK) = q11EdgeS005G029082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogArgument = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (978213188165090918455041421726996249 : Int) * 1 * (925794812496896269056777994506250000 : Int) = (978213188165090918455041421726996249 : Int) * 925794812496896269056777994506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK) = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (925794812496896269056777994506250000 : Nat) := by decide +kernel
  have hInt17 : ((1161765825768 : Int)-1) * 925794812496896269056777994506250000 < (978213188165090918455041421726996249 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (978213188165090918455041421726996249 : Int) * 1099511627776 ≤ (1161765825768 : Int) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK)) = N3.frac (1161765825768) 1099511627776 := root129_rup_cert (1161765825768 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P05LogUp = N3.frac (145220728221) (137438953472) := by simp only [q11EdgeS005G029082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1161765825768 : Int) * 137438953472 = (145220728221 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082P05LogArgument / pow2z q11EdgeS005G029082P05LogK)) = q11EdgeS005G029082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P05LogY_exact : logCoordinate q11EdgeS005G029082P05LogDown = q11EdgeS005G029082P05LogY := by
  have hBridge1 : q11EdgeS005G029082P05LogDown = N3.frac (1161765825767) (1099511627776) := by simp only [q11EdgeS005G029082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1161765825767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (62254197991 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P05LogDown - (1 : Rat)) = N3.frac (62254197991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1161765825767 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2261277453543 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P05LogDown + (1 : Rat)) = N3.frac (2261277453543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62254197991 : Int) * 1099511627776 * (2261277453543 : Int) = (62254197991 : Int) * 1099511627776 * (2261277453543 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P05LogDown - (1 : Rat)) / (q11EdgeS005G029082P05LogDown + (1 : Rat))) = N3.frac (62254197991) (2261277453543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P05LogDown = ((q11EdgeS005G029082P05LogDown - (1 : Rat)) / (q11EdgeS005G029082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P05LogDown = N3.frac (62254197991) (2261277453543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62254197991 : Int) * 2261277453543 = (62254197991 : Int) * 2261277453543 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P05LogDown = q11EdgeS005G029082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P05LogH0 : Rat := ((448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796 : Rat) / 448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955)
def q11EdgeS005G029082P05LogH1 : Rat := ((29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961 : Rat) / 87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795)
def q11EdgeS005G029082P05LogH2 : Rat := ((3433426689095712261518697405421222877863679899669702491268924971899687376416 : Rat) / 17157839069535629148593720322893301919304838900993560135971049176460962892955)
def q11EdgeS005G029082P05LogH3 : Rat := ((95927459118864589058462870783722571596527072590365 : Rat) / 671096356015622087654956823447725245420910323164559)
def q11EdgeS005G029082P05LogH4 : Rat := ((2084519007682540126359484 : Rat) / 18749044313640353251927113)
def q11EdgeS005G029082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P05LogP1 : Rat := ((3875585167502628436081 : Rat) / 5113375721901914523252849)
def q11EdgeS005G029082P05LogP2 : Rat := ((15020160390566376512028497765811231902638561 : Rat) / 26146611273335925493050265848612671899515986616801)
def q11EdgeS005G029082P05LogP3 : Rat := ((58211910823189535265751002994534545600796697255311920972834319441 : Rat) / 133697447295082824534496521996571183786790952475274494566008175400994516049)
def q11EdgeS005G029082P05LogP4 : Rat := ((225605218158339084203914383739860290356632829711132915369660354382490909713553804150721 : Rat) / 683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601)
def q11EdgeS005G029082P05LogP5 : Rat := ((874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401 : Rat) / 3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249)
def q11EdgeS005G029082P05LogP6 : Rat := ((3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481 : Rat) / 17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401)
theorem q11EdgeS005G029082P05LogH6_exact : hsum (q11EdgeS005G029082P05LogY ^ 2) 6 0 = q11EdgeS005G029082P05LogH6 := by
  have hBridge1 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge8 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P05LogH5_exact : hsum (q11EdgeS005G029082P05LogY ^ 2) 5 1 = q11EdgeS005G029082P05LogH5 := by
  have hBridge1 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge8 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3875585167502628436081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5113375721901914523252849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH6)) = q11EdgeS005G029082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 5 0 q11EdgeS005G029082P05LogH6 q11EdgeS005G029082P05LogH5 q11EdgeS005G029082P05LogH6_exact hBridge32
theorem q11EdgeS005G029082P05LogH4_exact : hsum (q11EdgeS005G029082P05LogY ^ 2) 4 2 = q11EdgeS005G029082P05LogH4 := by
  have hBridge1 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge8 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogH4 = N3.frac (2084519007682540126359484) (18749044313640353251927113) := by simp only [q11EdgeS005G029082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56247132940921059755781339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3875585167502628436081 : Int) * (1 : Int) * (56247132940921059755781339 : Int) = (3875585167502628436081 : Int) * 5113375721901914523252849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH5) = N3.frac (3875585167502628436081) (56247132940921059755781339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56247132940921059755781339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18749044313640353251927113 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56247132940921059755781339 + (3875585167502628436081 : Int) * 9) * (18749044313640353251927113 : Int) = (2084519007682540126359484 : Int) * 9 * 56247132940921059755781339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH5)) = N3.frac (2084519007682540126359484) (18749044313640353251927113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18749044313640353251927113 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18749044313640353251927113 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2084519007682540126359484 : Int) * 18749044313640353251927113 = (2084519007682540126359484 : Int) * 18749044313640353251927113 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH5)) = q11EdgeS005G029082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 4 1 q11EdgeS005G029082P05LogH5 q11EdgeS005G029082P05LogH4 q11EdgeS005G029082P05LogH5_exact hBridge32
theorem q11EdgeS005G029082P05LogH3_exact : hsum (q11EdgeS005G029082P05LogY ^ 2) 3 3 = q11EdgeS005G029082P05LogH3 := by
  have hBridge1 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge8 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogH3 = N3.frac (95927459118864589058462870783722571596527072590365) (671096356015622087654956823447725245420910323164559) := by simp only [q11EdgeS005G029082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P05LogH4 = N3.frac (2084519007682540126359484) (18749044313640353251927113) := by simp only [q11EdgeS005G029082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18749044313640353251927113 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (95870908002231726807850974778246463631558617594937 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3875585167502628436081 : Int) * (2084519007682540126359484 : Int) * (95870908002231726807850974778246463631558617594937 : Int) = (8078730947551750087413715068015423566922142204 : Int) * 5113375721901914523252849 * 18749044313640353251927113 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH4) = N3.frac (8078730947551750087413715068015423566922142204) (95870908002231726807850974778246463631558617594937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (95870908002231726807850974778246463631558617594937 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (671096356015622087654956823447725245420910323164559 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 95870908002231726807850974778246463631558617594937 + (8078730947551750087413715068015423566922142204 : Int) * 7) * (671096356015622087654956823447725245420910323164559 : Int) = (95927459118864589058462870783722571596527072590365 : Int) * 7 * 95870908002231726807850974778246463631558617594937 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH4)) = N3.frac (95927459118864589058462870783722571596527072590365) (671096356015622087654956823447725245420910323164559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (671096356015622087654956823447725245420910323164559 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (671096356015622087654956823447725245420910323164559 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (95927459118864589058462870783722571596527072590365 : Int) * 671096356015622087654956823447725245420910323164559 = (95927459118864589058462870783722571596527072590365 : Int) * 671096356015622087654956823447725245420910323164559 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH4)) = q11EdgeS005G029082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 3 2 q11EdgeS005G029082P05LogH4 q11EdgeS005G029082P05LogH3 q11EdgeS005G029082P05LogH4_exact hBridge32
theorem q11EdgeS005G029082P05LogH2_exact : hsum (q11EdgeS005G029082P05LogY ^ 2) 2 4 = q11EdgeS005G029082P05LogH2 := by
  have hBridge1 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge8 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogH2 = N3.frac (3433426689095712261518697405421222877863679899669702491268924971899687376416) (17157839069535629148593720322893301919304838900993560135971049176460962892955) := by simp only [q11EdgeS005G029082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P05LogH3 = N3.frac (95927459118864589058462870783722571596527072590365) (671096356015622087654956823447725245420910323164559) := by simp only [q11EdgeS005G029082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (671096356015622087654956823447725245420910323164559 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3431567813907125829718744064578660383860967780198712027194209835292192578591 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3875585167502628436081 : Int) * (95927459118864589058462870783722571596527072590365 : Int) * (3431567813907125829718744064578660383860967780198712027194209835292192578591 : Int) = (371775037717286359990668168512498800542423894198092814943027321498959565 : Int) * 5113375721901914523252849 * 671096356015622087654956823447725245420910323164559 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH3) = N3.frac (371775037717286359990668168512498800542423894198092814943027321498959565) (3431567813907125829718744064578660383860967780198712027194209835292192578591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3431567813907125829718744064578660383860967780198712027194209835292192578591 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17157839069535629148593720322893301919304838900993560135971049176460962892955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3431567813907125829718744064578660383860967780198712027194209835292192578591 + (371775037717286359990668168512498800542423894198092814943027321498959565 : Int) * 5) * (17157839069535629148593720322893301919304838900993560135971049176460962892955 : Int) = (3433426689095712261518697405421222877863679899669702491268924971899687376416 : Int) * 5 * 3431567813907125829718744064578660383860967780198712027194209835292192578591 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH3)) = N3.frac (3433426689095712261518697405421222877863679899669702491268924971899687376416) (17157839069535629148593720322893301919304838900993560135971049176460962892955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17157839069535629148593720322893301919304838900993560135971049176460962892955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17157839069535629148593720322893301919304838900993560135971049176460962892955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3433426689095712261518697405421222877863679899669702491268924971899687376416 : Int) * 17157839069535629148593720322893301919304838900993560135971049176460962892955 = (3433426689095712261518697405421222877863679899669702491268924971899687376416 : Int) * 17157839069535629148593720322893301919304838900993560135971049176460962892955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH3)) = q11EdgeS005G029082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 2 3 q11EdgeS005G029082P05LogH3 q11EdgeS005G029082P05LogH2 q11EdgeS005G029082P05LogH3_exact hBridge32
theorem q11EdgeS005G029082P05LogH1_exact : hsum (q11EdgeS005G029082P05LogY ^ 2) 1 5 = q11EdgeS005G029082P05LogH1 := by
  have hBridge1 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge8 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogH1 = N3.frac (29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961) (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795) := by simp only [q11EdgeS005G029082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P05LogH2 = N3.frac (3433426689095712261518697405421222877863679899669702491268924971899687376416) (17157839069535629148593720322893301919304838900993560135971049176460962892955) := by simp only [q11EdgeS005G029082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17157839069535629148593720322893301919304838900993560135971049176460962892955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3875585167502628436081 : Int) * (3433426689095712261518697405421222877863679899669702491268924971899687376416 : Int) * (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) = (13306537549967000971180832227741795327276672133343106676747370180775369523795061959092792042865696 : Int) * 5113375721901914523252849 * 17157839069535629148593720322893301919304838900993560135971049176460962892955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH2) = N3.frac (13306537549967000971180832227741795327276672133343106676747370180775369523795061959092792042865696) (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 + (13306537549967000971180832227741795327276672133343106676747370180775369523795061959092792042865696 : Int) * 3) * (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) = (29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961 : Int) * 3 * 87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH2)) = N3.frac (29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961) (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961 : Int) * 87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 = (29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961 : Int) * 87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH2)) = q11EdgeS005G029082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 1 4 q11EdgeS005G029082P05LogH2 q11EdgeS005G029082P05LogH1 q11EdgeS005G029082P05LogH2_exact hBridge32
theorem q11EdgeS005G029082P05LogH0_exact : hsum (q11EdgeS005G029082P05LogY ^ 2) 0 6 = q11EdgeS005G029082P05LogH0 := by
  have hBridge1 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge8 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P05LogH0 = N3.frac (448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796) (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955) := by simp only [q11EdgeS005G029082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P05LogH1 = N3.frac (29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961) (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795) := by simp only [q11EdgeS005G029082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3875585167502628436081 : Int) * (29258132450371174026747302178260643858029462140308293087544607985246107705435626706790488422704791961 : Int) * (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) = (113392384153485855058618325128361624953293709419120360247181271504236698999619195576061867582174137282702688522301891144841 : Int) * 5113375721901914523252849 * 87734477738463621077328364038098706188106556404524849942603581845195997007735494934494186891985778795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH1) = N3.frac (113392384153485855058618325128361624953293709419120360247181271504236698999619195576061867582174137282702688522301891144841) (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 + (113392384153485855058618325128361624953293709419120360247181271504236698999619195576061867582174137282702688522301891144841 : Int) * 1) * (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) = (448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796 : Int) * 1 * 448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH1)) = N3.frac (448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796) (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796 : Int) * 448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 = (448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796 : Int) * 448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P05LogY ^ 2) * q11EdgeS005G029082P05LogH1)) = q11EdgeS005G029082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 0 5 q11EdgeS005G029082P05LogH1 q11EdgeS005G029082P05LogH0 q11EdgeS005G029082P05LogH1_exact hBridge32
theorem q11EdgeS005G029082P05LogP0_exact : (q11EdgeS005G029082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P05LogP0 := by
  have hBridge1 : q11EdgeS005G029082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P05LogP1_exact : (q11EdgeS005G029082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P05LogP1 := by
  have hBridge1 : q11EdgeS005G029082P05LogP1 = N3.frac (3875585167502628436081) (5113375721901914523252849) := by simp only [q11EdgeS005G029082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge10 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3875585167502628436081 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 1 * 5113375721901914523252849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogP0 * (q11EdgeS005G029082P05LogY ^ 2)) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3875585167502628436081 : Int) * 5113375721901914523252849 = (3875585167502628436081 : Int) * 5113375721901914523252849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P05LogP0 * (q11EdgeS005G029082P05LogY ^ 2)) = q11EdgeS005G029082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 0 q11EdgeS005G029082P05LogP0 q11EdgeS005G029082P05LogP1 q11EdgeS005G029082P05LogP0_exact hBridge19
theorem q11EdgeS005G029082P05LogP2_exact : (q11EdgeS005G029082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P05LogP2 := by
  have hBridge1 : q11EdgeS005G029082P05LogP2 = N3.frac (15020160390566376512028497765811231902638561) (26146611273335925493050265848612671899515986616801) := by simp only [q11EdgeS005G029082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P05LogP1 = N3.frac (3875585167502628436081) (5113375721901914523252849) := by simp only [q11EdgeS005G029082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge10 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge9.trans hBridge8
  have hInt11 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26146611273335925493050265848612671899515986616801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3875585167502628436081 : Int) * (3875585167502628436081 : Int) * (26146611273335925493050265848612671899515986616801 : Int) = (15020160390566376512028497765811231902638561 : Int) * 5113375721901914523252849 * 5113375721901914523252849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogP1 * (q11EdgeS005G029082P05LogY ^ 2)) = N3.frac (15020160390566376512028497765811231902638561) (26146611273335925493050265848612671899515986616801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26146611273335925493050265848612671899515986616801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26146611273335925493050265848612671899515986616801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15020160390566376512028497765811231902638561 : Int) * 26146611273335925493050265848612671899515986616801 = (15020160390566376512028497765811231902638561 : Int) * 26146611273335925493050265848612671899515986616801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P05LogP1 * (q11EdgeS005G029082P05LogY ^ 2)) = q11EdgeS005G029082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 1 q11EdgeS005G029082P05LogP1 q11EdgeS005G029082P05LogP2 q11EdgeS005G029082P05LogP1_exact hBridge19
theorem q11EdgeS005G029082P05LogP3_exact : (q11EdgeS005G029082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P05LogP3 := by
  have hBridge1 : q11EdgeS005G029082P05LogP3 = N3.frac (58211910823189535265751002994534545600796697255311920972834319441) (133697447295082824534496521996571183786790952475274494566008175400994516049) := by simp only [q11EdgeS005G029082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P05LogP2 = N3.frac (15020160390566376512028497765811231902638561) (26146611273335925493050265848612671899515986616801) := by simp only [q11EdgeS005G029082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge10 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge9.trans hBridge8
  have hInt11 : (26146611273335925493050265848612671899515986616801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (133697447295082824534496521996571183786790952475274494566008175400994516049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15020160390566376512028497765811231902638561 : Int) * (3875585167502628436081 : Int) * (133697447295082824534496521996571183786790952475274494566008175400994516049 : Int) = (58211910823189535265751002994534545600796697255311920972834319441 : Int) * 26146611273335925493050265848612671899515986616801 * 5113375721901914523252849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogP2 * (q11EdgeS005G029082P05LogY ^ 2)) = N3.frac (58211910823189535265751002994534545600796697255311920972834319441) (133697447295082824534496521996571183786790952475274494566008175400994516049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133697447295082824534496521996571183786790952475274494566008175400994516049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (133697447295082824534496521996571183786790952475274494566008175400994516049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58211910823189535265751002994534545600796697255311920972834319441 : Int) * 133697447295082824534496521996571183786790952475274494566008175400994516049 = (58211910823189535265751002994534545600796697255311920972834319441 : Int) * 133697447295082824534496521996571183786790952475274494566008175400994516049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P05LogP2 * (q11EdgeS005G029082P05LogY ^ 2)) = q11EdgeS005G029082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 2 q11EdgeS005G029082P05LogP2 q11EdgeS005G029082P05LogP3 q11EdgeS005G029082P05LogP2_exact hBridge19
theorem q11EdgeS005G029082P05LogP4_exact : (q11EdgeS005G029082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P05LogP4 := by
  have hBridge1 : q11EdgeS005G029082P05LogP4 = N3.frac (225605218158339084203914383739860290356632829711132915369660354382490909713553804150721) (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601) := by simp only [q11EdgeS005G029082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P05LogP3 = N3.frac (58211910823189535265751002994534545600796697255311920972834319441) (133697447295082824534496521996571183786790952475274494566008175400994516049) := by simp only [q11EdgeS005G029082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge10 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge9.trans hBridge8
  have hInt11 : (133697447295082824534496521996571183786790952475274494566008175400994516049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58211910823189535265751002994534545600796697255311920972834319441 : Int) * (3875585167502628436081 : Int) * (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 : Int) = (225605218158339084203914383739860290356632829711132915369660354382490909713553804150721 : Int) * 133697447295082824534496521996571183786790952475274494566008175400994516049 * 5113375721901914523252849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogP3 * (q11EdgeS005G029082P05LogY ^ 2)) = N3.frac (225605218158339084203914383739860290356632829711132915369660354382490909713553804150721) (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (225605218158339084203914383739860290356632829711132915369660354382490909713553804150721 : Int) * 683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 = (225605218158339084203914383739860290356632829711132915369660354382490909713553804150721 : Int) * 683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P05LogP3 * (q11EdgeS005G029082P05LogY ^ 2)) = q11EdgeS005G029082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 3 q11EdgeS005G029082P05LogP3 q11EdgeS005G029082P05LogP4 q11EdgeS005G029082P05LogP3_exact hBridge19
theorem q11EdgeS005G029082P05LogP5_exact : (q11EdgeS005G029082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P05LogP5 := by
  have hBridge1 : q11EdgeS005G029082P05LogP5 = N3.frac (874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401) (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249) := by simp only [q11EdgeS005G029082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P05LogP4 = N3.frac (225605218158339084203914383739860290356632829711132915369660354382490909713553804150721) (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601) := by simp only [q11EdgeS005G029082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge10 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge9.trans hBridge8
  have hInt11 : (683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (225605218158339084203914383739860290356632829711132915369660354382490909713553804150721 : Int) * (3875585167502628436081 : Int) * (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 : Int) = (874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401 : Int) * 683645281078937307096065174322847061206025114840453376176131806585942833826510350138915742015473601 * 5113375721901914523252849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogP4 * (q11EdgeS005G029082P05LogY ^ 2)) = N3.frac (874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401) (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401 : Int) * 3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 = (874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401 : Int) * 3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P05LogP4 * (q11EdgeS005G029082P05LogY ^ 2)) = q11EdgeS005G029082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 4 q11EdgeS005G029082P05LogP4 q11EdgeS005G029082P05LogP5 q11EdgeS005G029082P05LogP4_exact hBridge19
theorem q11EdgeS005G029082P05LogP6_exact : (q11EdgeS005G029082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P05LogP6 := by
  have hBridge1 : q11EdgeS005G029082P05LogP6 = N3.frac (3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481) (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401) := by simp only [q11EdgeS005G029082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P05LogP5 = N3.frac (874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401) (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249) := by simp only [q11EdgeS005G029082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge10 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge9.trans hBridge8
  have hInt11 : (3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (874352237205653610071693385882059785556066208577092546514970319519719726117604982661479860224332062638564401 : Int) * (3875585167502628436081 : Int) * (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 : Int) = (3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481 : Int) * 3495735182661848318344510369368059134405325239613352585127742171632357264417263191194895139276924808389192958917877807539249 * 5113375721901914523252849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P05LogP5 * (q11EdgeS005G029082P05LogY ^ 2)) = N3.frac (3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481) (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481 : Int) * 17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 = (3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481 : Int) * 17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P05LogP5 * (q11EdgeS005G029082P05LogY ^ 2)) = q11EdgeS005G029082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05LogY ^ 2) 5 q11EdgeS005G029082P05LogP5 q11EdgeS005G029082P05LogP6 q11EdgeS005G029082P05LogP5_exact hBridge19
def q11EdgeS005G029082P05LogPositive : QI := ⟨((60555608147 : Rat) / 1099511627776), ((60555608149 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P05LogPositive_exact : logPos q11EdgeS005G029082P05LogArgument q11EdgeS005G029082P05LogK = q11EdgeS005G029082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P05LogArgument q11EdgeS005G029082P05LogK q11EdgeS005G029082P05LogDown q11EdgeS005G029082P05LogUp q11EdgeS005G029082P05LogY q11EdgeS005G029082P05LogH0 q11EdgeS005G029082P05LogP6 q11EdgeS005G029082P05LogPositive
    q11EdgeS005G029082P05LogDown_exact q11EdgeS005G029082P05LogUp_exact q11EdgeS005G029082P05LogY_exact q11EdgeS005G029082P05LogH0_exact q11EdgeS005G029082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P05LogDown = N3.frac (1161765825767) (1099511627776) := by simp only [q11EdgeS005G029082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P05LogUp = N3.frac (145220728221) (137438953472) := by simp only [q11EdgeS005G029082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P05LogY = N3.frac (62254197991) (2261277453543) := by simp only [q11EdgeS005G029082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P05LogH0 = N3.frac (448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796) (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955) := by simp only [q11EdgeS005G029082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P05LogP6 = N3.frac (3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481) (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401) := by simp only [q11EdgeS005G029082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1161765825767 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2261277453543 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2261277453543 ≤ (62254197991 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62254197991 : Int) * (448732740825757353375937449060695950540303366126466035451640759964323418965881728732254271408120857880562465749649953858681796 : Int) * (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 : Int) = (27935496892410787109589762209056042681187989180040779316143268976624696220660045614387110839996606251753308373221864466462390962451471836 : Int) * 2261277453543 * 448619348441603867520878830735567588915350072417046915091393578692819182266882109536678209540538683743279763061127651967536955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0) = N3.frac (27935496892410787109589762209056042681187989180040779316143268976624696220660045614387110839996606251753308373221864466462390962451471836) (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (27935496892410787109589762209056042681187989180040779316143268976624696220660045614387110839996606251753308373221864466462390962451471836 : Int) * (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 : Int) = (55870993784821574219179524418112085362375978360081558632286537953249392441320091228774221679993212503506616746443728932924781924902943672 : Int) * 1 * 1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) = N3.frac (55870993784821574219179524418112085362375978360081558632286537953249392441320091228774221679993212503506616746443728932924781924902943672) (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (40420351245431647270743881422092405767593155193736488834348814324244275409351190936906045738077037326520971134505802216398362771695739253030955582004017652380743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62254197991 : Int) * (3388626561686970957304457908498265153141542399560295840619271688752697613093021961346060970871127377630169577156686522233630552481 : Int) * (40420351245431647270743881422092405767593155193736488834348814324244275409351190936906045738077037326520971134505802216398362771695739253030955582004017652380743 : Int) = (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671 : Int) * 2261277453543 * 17875007413221449674696170177898282595662703821374740722425772186730011636460956928980508490322183040966280639451063340689682000602003051371718570401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) = N3.frac (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671) (40420351245431647270743881422092405767593155193736488834348814324244275409351190936906045738077037326520971134505802216398362771695739253030955582004017652380743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2261277453543 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (62254197991 : Int) * (62254197991 : Int) * (5113375721901914523252849 : Int) = (3875585167502628436081 : Int) * 2261277453543 * 2261277453543 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) = N3.frac (3875585167502628436081) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082P05LogY ^ 2) = (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogY) := pow_two q11EdgeS005G029082P05LogY
  have hBridge38 : (q11EdgeS005G029082P05LogY ^ 2) = N3.frac (3875585167502628436081) (5113375721901914523252849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5113375721901914523252849 - (3875585167502628436081 : Int) * 1) * (5113375721901914523252849 : Int) = (5109500136734411894816768 : Int) * 1 * 5113375721901914523252849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2)) = N3.frac (5109500136734411894816768) (5113375721901914523252849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40420351245431647270743881422092405767593155193736488834348814324244275409351190936906045738077037326520971134505802216398362771695739253030955582004017652380743 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5113375721901914523252849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (40389715414569256709903554873977750682916279778122355198838078476841019072990921136942150050635428616096148656068239202008363315536577863489671309946114566782976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5109500136734411894816768 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671 : Int) * 5113375721901914523252849 * (40389715414569256709903554873977750682916279778122355198838078476841019072990921136942150050635428616096148656068239202008363315536577863489671309946114566782976 : Int) = (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671 : Int) * 40420351245431647270743881422092405767593155193736488834348814324244275409351190936906045738077037326520971134505802216398362771695739253030955582004017652380743 * (5109500136734411894816768 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))) = N3.frac (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671) (40389715414569256709903554873977750682916279778122355198838078476841019072990921136942150050635428616096148656068239202008363315536577863489671309946114566782976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (40389715414569256709903554873977750682916279778122355198838078476841019072990921136942150050635428616096148656068239202008363315536577863489671309946114566782976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671 : Int) * (20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 : Int) = (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671 : Int) * 1 * 40389715414569256709903554873977750682916279778122355198838078476841019072990921136942150050635428616096148656068239202008363315536577863489671309946114566782976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2)))) = N3.frac (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671) (20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G029082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G029082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G029082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G029082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((145220728221 : Int) * 1099511627776 - (1161765825767 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082P05LogUp - q11EdgeS005G029082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1161765825767 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1161765825767 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1161765825767 : Int) = (1 : Int) * 1099511627776 * (1161765825767 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082P05LogUp - q11EdgeS005G029082P05LogDown) / q11EdgeS005G029082P05LogDown) = N3.frac (1) (1161765825767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((55870993784821574219179524418112085362375978360081558632286537953249392441320091228774221679993212503506616746443728932924781924902943672 : Int) * 20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 - (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671 : Int) * 1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565) * (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) = (428209275574549965847939683550957489309796221377269803996701017605971511923438159303394521377736939534673350015536367810955243325791169457372917365785870645354809 : Int) * 1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 * 20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) = N3.frac (428209275574549965847939683550957489309796221377269803996701017605971511923438159303394521377736939534673350015536367810955243325791169457372917365785870645354809) (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((428209275574549965847939683550957489309796221377269803996701017605971511923438159303394521377736939534673350015536367810955243325791169457372917365785870645354809 : Int) * 1 + (0 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) * (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) = (428209275574549965847939683550957489309796221377269803996701017605971511923438159303394521377736939534673350015536367810955243325791169457372917365785870645354809 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) + ((q11EdgeS005G029082P05LogK : Rat) * L2.lo)) = N3.frac (428209275574549965847939683550957489309796221377269803996701017605971511923438159303394521377736939534673350015536367810955243325791169457372917365785870645354809) (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((55870993784821574219179524418112085362375978360081558632286537953249392441320091228774221679993212503506616746443728932924781924902943672 : Int) * 20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 + (210956228888822264941098530302576760323689516189347888604445919761831365040846103082148828548568847512369201231217113584653659972898890265671 : Int) * 1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565) * (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) = (428209275574549966010375979795350633314442089710253909445941945071769386148861517520004672459188438907927947997934380395479528273828346917556235544918016149921479 : Int) * 1014452817854149818986353206751179599061267045139620491261830208741679943096198758875283697228845882803488673753911131491214719304148181565 * 20194857707284628354951777436988875341458139889061177599419039238420509536495460568471075025317714308048074328034119601004181657768288931744835654973057283391488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) = N3.frac (428209275574549966010375979795350633314442089710253909445941945071769386148861517520004672459188438907927947997934380395479528273828346917556235544918016149921479) (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1161765825767 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((428209275574549966010375979795350633314442089710253909445941945071769386148861517520004672459188438907927947997934380395479528273828346917556235544918016149921479 : Int) * 1161765825767 + (1 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) * (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) = (428209275581242382024740577612332199102552491431685770068068883844998464451044483793587747763562403537411251259832977743543981693622455739150044927767877420818119 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 * 1161765825767 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) + ((q11EdgeS005G029082P05LogUp - q11EdgeS005G029082P05LogDown) / q11EdgeS005G029082P05LogDown)) = N3.frac (428209275581242382024740577612332199102552491431685770068068883844998464451044483793587747763562403537411251259832977743543981693622455739150044927767877420818119) (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((428209275581242382024740577612332199102552491431685770068068883844998464451044483793587747763562403537411251259832977743543981693622455739150044927767877420818119 : Int) * 1 + (0 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) * (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Int) = (428209275581242382024740577612332199102552491431685770068068883844998464451044483793587747763562403537411251259832977743543981693622455739150044927767877420818119 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) + ((q11EdgeS005G029082P05LogUp - q11EdgeS005G029082P05LogDown) / q11EdgeS005G029082P05LogDown)) + ((q11EdgeS005G029082P05LogK : Rat) * L2.hi)) = N3.frac (428209275581242382024740577612332199102552491431685770068068883844998464451044483793587747763562403537411251259832977743543981693622455739150044927767877420818119) (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Nat) := by decide +kernel
  have hInt113 : (60555608147 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 ≤ (428209275574549965847939683550957489309796221377269803996701017605971511923438159303394521377736939534673350015536367810955243325791169457372917365785870645354809 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (428209275574549965847939683550957489309796221377269803996701017605971511923438159303394521377736939534673350015536367810955243325791169457372917365785870645354809 : Int) * 1099511627776 < ((60555608147 : Int)+1) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) + ((q11EdgeS005G029082P05LogK : Rat) * L2.lo))) = N3.frac (60555608147) 1099511627776 := root129_rdn_cert (60555608147 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 : Nat) := by decide +kernel
  have hInt117 : ((60555608149 : Int)-1) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 < (428209275581242382024740577612332199102552491431685770068068883844998464451044483793587747763562403537411251259832977743543981693622455739150044927767877420818119 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (428209275581242382024740577612332199102552491431685770068068883844998464451044483793587747763562403537411251259832977743543981693622455739150044927767877420818119 : Int) * 1099511627776 ≤ (60555608149 : Int) * 7775020217304581916656434313240717006461383857288553375776330106791896171550752318861363884747320008598508616293136046386609938240791238721761727164627054105722880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) + ((q11EdgeS005G029082P05LogUp - q11EdgeS005G029082P05LogDown) / q11EdgeS005G029082P05LogDown)) + ((q11EdgeS005G029082P05LogK : Rat) * L2.hi))) = N3.frac (60555608149) 1099511627776 := root129_rup_cert (60555608149 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082P05LogPositive.lo = N3.frac (60555608147) (1099511627776) := by simp only [q11EdgeS005G029082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082P05LogPositive.hi = N3.frac (60555608149) (1099511627776) := by simp only [q11EdgeS005G029082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (60555608147 : Int) * 1099511627776 = (60555608147 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) + ((q11EdgeS005G029082P05LogK : Rat) * L2.lo))) = q11EdgeS005G029082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (60555608149 : Int) * 1099511627776 = (60555608149 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P05LogY * q11EdgeS005G029082P05LogP6) / ((1 : Rat) - (q11EdgeS005G029082P05LogY ^ 2))))) + ((q11EdgeS005G029082P05LogUp - q11EdgeS005G029082P05LogDown) / q11EdgeS005G029082P05LogDown)) + ((q11EdgeS005G029082P05LogK : Rat) * L2.hi))) = q11EdgeS005G029082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082P05LogValue : QI := ⟨((60555608147 : Rat) / 1099511627776), ((60555608149 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P05LogValue_exact : logI q11EdgeS005G029082P05LogArgument = q11EdgeS005G029082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P05LogArgument q11EdgeS005G029082P05LogK q11EdgeS005G029082P05LogPositive q11EdgeS005G029082P05LogValue q11EdgeS005G029082P05LogK_exact q11EdgeS005G029082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P05LogArgument = N3.frac (978213188165090918455041421726996249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (925794812496896269056777994506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 925794812496896269056777994506250000 < (978213188165090918455041421726996249 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P05LogPositive.lo = N3.frac (60555608147) (1099511627776) := by simp only [q11EdgeS005G029082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P05LogPositive.hi = N3.frac (60555608149) (1099511627776) := by simp only [q11EdgeS005G029082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P05LogValue.lo = N3.frac (60555608147) (1099511627776) := by simp only [q11EdgeS005G029082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P05LogValue.hi = N3.frac (60555608149) (1099511627776) := by simp only [q11EdgeS005G029082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (60555608147 : Int) * 1099511627776 = (60555608147 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P05LogPositive.lo = q11EdgeS005G029082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (60555608149 : Int) * 1099511627776 = (60555608149 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P05LogPositive.hi = q11EdgeS005G029082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P05AtanMagnitude : Rat := ((826641812107293307 : Rat) / 543025324125000000)
def q11EdgeS005G029082P05AtanReduced : Rat := ((543025324125000000 : Rat) / 826641812107293307)
def q11EdgeS005G029082P05AtanRatio : Rat := ((-307824139821879921 : Rat) / 4935643220804173228)
def q11EdgeS005G029082P05AtanDown : Rat := ((-68573883059 : Rat) / 1099511627776)
def q11EdgeS005G029082P05AtanUp : Rat := ((-34286941529 : Rat) / 549755813888)
def q11EdgeS005G029082P05AtanIndex : Nat := 3
theorem q11EdgeS005G029082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P05AtanArgument = q11EdgeS005G029082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P05AtanArgument = N3.frac (-826641812107293307) (543025324125000000) := by simp only [q11EdgeS005G029082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-826641812107293307 : Int) * 1 < (0 : Int) * 543025324125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P05AtanArgument) = N3.frac (826641812107293307) (543025324125000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-826641812107293307) (543025324125000000))
  have hBridge8 : q11EdgeS005G029082P05AtanMagnitude = N3.frac (826641812107293307) (543025324125000000) := by simp only [q11EdgeS005G029082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (826641812107293307 : Int) * 543025324125000000 = (826641812107293307 : Int) * 543025324125000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P05AtanArgument) = q11EdgeS005G029082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P05AtanMagnitude = q11EdgeS005G029082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P05AtanMagnitude = N3.frac (826641812107293307) (543025324125000000) := by simp only [q11EdgeS005G029082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 543025324125000000 < (826641812107293307 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 543025324125000000 * (826641812107293307 : Int) = (543025324125000000 : Int) * 1 * (826641812107293307 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082P05AtanMagnitude) = N3.frac (543025324125000000) (826641812107293307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082P05AtanReduced = N3.frac (543025324125000000) (826641812107293307) := by simp only [q11EdgeS005G029082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (543025324125000000 : Int) * 826641812107293307 = (543025324125000000 : Int) * 826641812107293307 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082P05AtanMagnitude) = q11EdgeS005G029082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082P05AtanIndex_exact : atIdx q11EdgeS005G029082P05AtanReduced = q11EdgeS005G029082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P05AtanReduced = N3.frac (543025324125000000) (826641812107293307) := by simp only [q11EdgeS005G029082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (826641812107293307 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 826641812107293307 ≤ (543025324125000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (826641812107293307 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 826641812107293307 ≤ (543025324125000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (826641812107293307 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 826641812107293307 ≤ (543025324125000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G029082P05AtanIndex]
theorem q11EdgeS005G029082P05AtanRatio_exact : (q11EdgeS005G029082P05AtanReduced - (q11EdgeS005G029082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P05AtanReduced * ((q11EdgeS005G029082P05AtanIndex : Rat) / 4)) = q11EdgeS005G029082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P05AtanReduced = N3.frac (543025324125000000) (826641812107293307) := by simp only [q11EdgeS005G029082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G029082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G029082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3306567248429173228 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((543025324125000000 : Int) * 4 - (3 : Int) * 826641812107293307) * (3306567248429173228 : Int) = (-307824139821879921 : Int) * 826641812107293307 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P05AtanReduced - ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-307824139821879921) (3306567248429173228) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (543025324125000000 : Int) * (3 : Int) * (826641812107293307 : Int) = (407268993093750000 : Int) * 826641812107293307 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P05AtanReduced * ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (407268993093750000) (826641812107293307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 826641812107293307 + (407268993093750000 : Int) * 1) * (826641812107293307 : Int) = (1233910805201043307 : Int) * 1 * 826641812107293307 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P05AtanReduced * ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1233910805201043307) (826641812107293307) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3306567248429173228 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (826641812107293307 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4935643220804173228 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1233910805201043307 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-307824139821879921 : Int) * 826641812107293307 * (4935643220804173228 : Int) = (-307824139821879921 : Int) * 3306567248429173228 * (1233910805201043307 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P05AtanReduced - ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P05AtanReduced * ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-307824139821879921) (4935643220804173228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P05AtanRatio = N3.frac (-307824139821879921) (4935643220804173228) := by simp only [q11EdgeS005G029082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4935643220804173228 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4935643220804173228 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-307824139821879921 : Int) * 4935643220804173228 = (-307824139821879921 : Int) * 4935643220804173228 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P05AtanReduced - ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P05AtanReduced * ((q11EdgeS005G029082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P05AtanDown_exact : rdn q11EdgeS005G029082P05AtanRatio = q11EdgeS005G029082P05AtanDown := by
  have hBridge1 : q11EdgeS005G029082P05AtanRatio = N3.frac (-307824139821879921) (4935643220804173228) := by simp only [q11EdgeS005G029082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4935643220804173228 : Nat) := by decide +kernel
  have hInt3 : (-68573883059 : Int) * 4935643220804173228 ≤ (-307824139821879921 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-307824139821879921 : Int) * 1099511627776 < ((-68573883059 : Int)+1) * 4935643220804173228 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P05AtanRatio) = N3.frac (-68573883059) 1099511627776 := root129_rdn_cert (-68573883059 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-68573883059 : Int) * 1099511627776 = (-68573883059 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P05AtanRatio) = q11EdgeS005G029082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P05AtanUp_exact : rup q11EdgeS005G029082P05AtanRatio = q11EdgeS005G029082P05AtanUp := by
  have hBridge1 : q11EdgeS005G029082P05AtanRatio = N3.frac (-307824139821879921) (4935643220804173228) := by simp only [q11EdgeS005G029082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4935643220804173228 : Nat) := by decide +kernel
  have hInt3 : ((-68573883058 : Int)-1) * 4935643220804173228 < (-307824139821879921 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-307824139821879921 : Int) * 1099511627776 ≤ (-68573883058 : Int) * 4935643220804173228 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P05AtanRatio) = N3.frac (-68573883058) 1099511627776 := root129_rup_cert (-68573883058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P05AtanUp = N3.frac (-34286941529) (549755813888) := by simp only [q11EdgeS005G029082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-68573883058 : Int) * 549755813888 = (-34286941529 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P05AtanRatio) = q11EdgeS005G029082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P05AtanH0 : Rat := ((812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G029082P05AtanH1 : Rat := ((223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G029082P05AtanH2 : Rat := ((111003033775631142871450670508286220276641067316784629017332328816210439863 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G029082P05AtanH3 : Rat := ((13113847600970830529386765003843957139773604029805 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G029082P05AtanH4 : Rat := ((1205078419892801477908237 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G029082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P05AtanP1 : Rat := ((4702377437789407197481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G029082P05AtanP2 : Rat := ((22112353567430870157703278995828806532745361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G029082P05AtanP3 : Rat := ((103980632511909032946235126659299138929881457286683217084013635641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G029082P05AtanP4 : Rat := ((488956180291072730026393556754821825023599292999852587146667458418705777155551667020321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G029082P05AtanP5 : Rat := ((2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G029082P05AtanP6 : Rat := ((10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G029082P05AtanH6_exact : hsum (-q11EdgeS005G029082P05AtanDown ^ 2) 6 0 = q11EdgeS005G029082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge8 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (-4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P05AtanH5_exact : hsum (-q11EdgeS005G029082P05AtanDown ^ 2) 5 1 = q11EdgeS005G029082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge8 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (-4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4702377437789407197481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH6)) = q11EdgeS005G029082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P05AtanDown ^ 2) 5 0 q11EdgeS005G029082P05AtanH6 q11EdgeS005G029082P05AtanH5 q11EdgeS005G029082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91d873e1e10a7c26 : q11EdgeS005G029082P05AtanH4 = N3.frac (1205078419892801477908237) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanH4_exact : hsum (-q11EdgeS005G029082P05AtanDown ^ 2) 4 2 = q11EdgeS005G029082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge8 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (-4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P05AtanH4 = N3.frac (1205078419892801477908237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91d873e1e10a7c26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4702377437789407197481 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-427488857980855199771 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH5) = N3.frac (-427488857980855199771) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-427488857980855199771 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205078419892801477908237 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH5)) = N3.frac (1205078419892801477908237) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205078419892801477908237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205078419892801477908237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH5)) = q11EdgeS005G029082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P05AtanDown ^ 2) 4 1 q11EdgeS005G029082P05AtanH5 q11EdgeS005G029082P05AtanH4 q11EdgeS005G029082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e39dfb4d4043fc4 : q11EdgeS005G029082P05AtanH3 = N3.frac (13113847600970830529386765003843957139773604029805) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanH3_exact : hsum (-q11EdgeS005G029082P05AtanDown ^ 2) 3 3 = q11EdgeS005G029082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge8 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (-4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P05AtanH3 = N3.frac (13113847600970830529386765003843957139773604029805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e39dfb4d4043fc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P05AtanH4 = N3.frac (1205078419892801477908237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91d873e1e10a7c26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4702377437789407197481 : Int) * (1205078419892801477908237 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-5666733572470819206628355800370005304255550997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH4) = N3.frac (-5666733572470819206628355800370005304255550997) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-5666733572470819206628355800370005304255550997 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13113847600970830529386765003843957139773604029805 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH4)) = N3.frac (13113847600970830529386765003843957139773604029805) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13113847600970830529386765003843957139773604029805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13113847600970830529386765003843957139773604029805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH4)) = q11EdgeS005G029082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P05AtanDown ^ 2) 3 2 q11EdgeS005G029082P05AtanH4 q11EdgeS005G029082P05AtanH3 q11EdgeS005G029082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2b0fa8352ae59dd : q11EdgeS005G029082P05AtanH2 = N3.frac (111003033775631142871450670508286220276641067316784629017332328816210439863) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanH2_exact : hsum (-q11EdgeS005G029082P05AtanDown ^ 2) 2 4 = q11EdgeS005G029082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge8 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (-4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P05AtanH2 = N3.frac (111003033775631142871450670508286220276641067316784629017332328816210439863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2b0fa8352ae59dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P05AtanH3 = N3.frac (13113847600970830529386765003843957139773604029805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e39dfb4d4043fc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4702377437789407197481 : Int) * (13113847600970830529386765003843957139773604029805 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-61666261081413978459414407703529244098083637275873068865772373044921205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH3) = N3.frac (-61666261081413978459414407703529244098083637275873068865772373044921205) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-61666261081413978459414407703529244098083637275873068865772373044921205 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111003033775631142871450670508286220276641067316784629017332328816210439863 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH3)) = N3.frac (111003033775631142871450670508286220276641067316784629017332328816210439863) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111003033775631142871450670508286220276641067316784629017332328816210439863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111003033775631142871450670508286220276641067316784629017332328816210439863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH3)) = q11EdgeS005G029082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P05AtanDown ^ 2) 2 3 q11EdgeS005G029082P05AtanH3 q11EdgeS005G029082P05AtanH2 q11EdgeS005G029082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7919a738ab1b3e1a : q11EdgeS005G029082P05AtanH1 = N3.frac (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanH1_exact : hsum (-q11EdgeS005G029082P05AtanDown ^ 2) 1 5 = q11EdgeS005G029082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge8 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (-4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P05AtanH1 = N3.frac (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7919a738ab1b3e1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P05AtanH2 = N3.frac (111003033775631142871450670508286220276641067316784629017332328816210439863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2b0fa8352ae59dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4702377437789407197481 : Int) * (111003033775631142871450670508286220276641067316784629017332328816210439863 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-521978161552703400477942791102823428617773416034839632358214643380643476921240432785985115585103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH2) = N3.frac (-521978161552703400477942791102823428617773416034839632358214643380643476921240432785985115585103) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-521978161552703400477942791102823428617773416034839632358214643380643476921240432785985115585103 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH2)) = N3.frac (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH2)) = q11EdgeS005G029082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P05AtanDown ^ 2) 1 4 q11EdgeS005G029082P05AtanH2 q11EdgeS005G029082P05AtanH1 q11EdgeS005G029082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21d734582c70f9a0 : q11EdgeS005G029082P05AtanH0 = N3.frac (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanH0_exact : hsum (-q11EdgeS005G029082P05AtanDown ^ 2) 0 6 = q11EdgeS005G029082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge8 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (-4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P05AtanH0 = N3.frac (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21d734582c70f9a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P05AtanH1 = N3.frac (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7919a738ab1b3e1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4702377437789407197481 : Int) * (223756660610142855250999336356700148604666201431413701212081154177952427730046017319625034012755377 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1052188272408237534249016385872467393511062915794642670263804091729056255756294819148831794193389240527007274764383605337 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH1) = N3.frac (-1052188272408237534249016385872467393511062915794642670263804091729056255756294819148831794193389240527007274764383605337) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1052188272408237534249016385872467393511062915794642670263804091729056255756294819148831794193389240527007274764383605337 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH1)) = N3.frac (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P05AtanDown ^ 2)) * q11EdgeS005G029082P05AtanH1)) = q11EdgeS005G029082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P05AtanDown ^ 2) 0 5 q11EdgeS005G029082P05AtanH1 q11EdgeS005G029082P05AtanH0 q11EdgeS005G029082P05AtanH1_exact hBridge33
theorem q11EdgeS005G029082P05AtanP0_exact : (q11EdgeS005G029082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ed6a114283c31a8a : q11EdgeS005G029082P05AtanP1 = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanP1_exact : (q11EdgeS005G029082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P05AtanP1 = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed6a114283c31a8a
  have hBridge2 : q11EdgeS005G029082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge10 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4702377437789407197481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P05AtanP0 * (q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4702377437789407197481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4702377437789407197481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P05AtanP0 * (q11EdgeS005G029082P05AtanDown ^ 2)) = q11EdgeS005G029082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05AtanDown ^ 2) 0 q11EdgeS005G029082P05AtanP0 q11EdgeS005G029082P05AtanP1 q11EdgeS005G029082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_65ac5b0ab724eafa : q11EdgeS005G029082P05AtanP2 = N3.frac (22112353567430870157703278995828806532745361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanP2_exact : (q11EdgeS005G029082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P05AtanP2 = N3.frac (22112353567430870157703278995828806532745361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65ac5b0ab724eafa
  have hBridge2 : q11EdgeS005G029082P05AtanP1 = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed6a114283c31a8a
  have hBridge3 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge10 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4702377437789407197481 : Int) * (4702377437789407197481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22112353567430870157703278995828806532745361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P05AtanP1 * (q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (22112353567430870157703278995828806532745361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22112353567430870157703278995828806532745361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22112353567430870157703278995828806532745361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P05AtanP1 * (q11EdgeS005G029082P05AtanDown ^ 2)) = q11EdgeS005G029082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05AtanDown ^ 2) 1 q11EdgeS005G029082P05AtanP1 q11EdgeS005G029082P05AtanP2 q11EdgeS005G029082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c154bda86062a50 : q11EdgeS005G029082P05AtanP3 = N3.frac (103980632511909032946235126659299138929881457286683217084013635641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanP3_exact : (q11EdgeS005G029082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P05AtanP3 = N3.frac (103980632511909032946235126659299138929881457286683217084013635641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c154bda86062a50
  have hBridge2 : q11EdgeS005G029082P05AtanP2 = N3.frac (22112353567430870157703278995828806532745361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65ac5b0ab724eafa
  have hBridge3 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge10 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22112353567430870157703278995828806532745361 : Int) * (4702377437789407197481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (103980632511909032946235126659299138929881457286683217084013635641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P05AtanP2 * (q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (103980632511909032946235126659299138929881457286683217084013635641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103980632511909032946235126659299138929881457286683217084013635641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (103980632511909032946235126659299138929881457286683217084013635641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P05AtanP2 * (q11EdgeS005G029082P05AtanDown ^ 2)) = q11EdgeS005G029082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05AtanDown ^ 2) 2 q11EdgeS005G029082P05AtanP2 q11EdgeS005G029082P05AtanP3 q11EdgeS005G029082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_84a5b00e6bc7796a : q11EdgeS005G029082P05AtanP4 = N3.frac (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanP4_exact : (q11EdgeS005G029082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P05AtanP4 = N3.frac (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84a5b00e6bc7796a
  have hBridge2 : q11EdgeS005G029082P05AtanP3 = N3.frac (103980632511909032946235126659299138929881457286683217084013635641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c154bda86062a50
  have hBridge3 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge10 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103980632511909032946235126659299138929881457286683217084013635641 : Int) * (4702377437789407197481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P05AtanP3 * (q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P05AtanP3 * (q11EdgeS005G029082P05AtanDown ^ 2)) = q11EdgeS005G029082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05AtanDown ^ 2) 3 q11EdgeS005G029082P05AtanP3 q11EdgeS005G029082P05AtanP4 q11EdgeS005G029082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5406c0c48ef952bf : q11EdgeS005G029082P05AtanP5 = N3.frac (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanP5_exact : (q11EdgeS005G029082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P05AtanP5 = N3.frac (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5406c0c48ef952bf
  have hBridge2 : q11EdgeS005G029082P05AtanP4 = N3.frac (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84a5b00e6bc7796a
  have hBridge3 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge10 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488956180291072730026393556754821825023599292999852587146667458418705777155551667020321 : Int) * (4702377437789407197481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P05AtanP4 * (q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P05AtanP4 * (q11EdgeS005G029082P05AtanDown ^ 2)) = q11EdgeS005G029082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05AtanDown ^ 2) 4 q11EdgeS005G029082P05AtanP4 q11EdgeS005G029082P05AtanP5 q11EdgeS005G029082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d021e7b40db6d9be : q11EdgeS005G029082P05AtanP6 = N3.frac (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanP6_exact : (q11EdgeS005G029082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P05AtanP6 = N3.frac (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d021e7b40db6d9be
  have hBridge2 : q11EdgeS005G029082P05AtanP5 = N3.frac (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5406c0c48ef952bf
  have hBridge3 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68573883059 : Int) * (-68573883059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4702377437789407197481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P05AtanDown ^ 2) = (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanDown) := pow_two q11EdgeS005G029082P05AtanDown
  have hBridge10 : (q11EdgeS005G029082P05AtanDown ^ 2) = N3.frac (4702377437789407197481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2299256510268430026176695766419332147745514921857032124699111878375835825896787825695562644160286294487011401 : Int) * (4702377437789407197481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P05AtanP5 * (q11EdgeS005G029082P05AtanDown ^ 2)) = N3.frac (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P05AtanP5 * (q11EdgeS005G029082P05AtanDown ^ 2)) = q11EdgeS005G029082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P05AtanDown ^ 2) 5 q11EdgeS005G029082P05AtanP5 q11EdgeS005G029082P05AtanP6 q11EdgeS005G029082P05AtanP5_exact hBridge19
def q11EdgeS005G029082P05AtanSeries : QI := ⟨((-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561 : Rat) / (4095 * 2 ^ 520)), ((-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G029082P05AtanShifted : QI := ⟨((779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919 : Rat) / (390529632568359375 * 2 ^ 520)), ((779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G029082P05AtanPositive : QI := ⟨((1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919 : Rat) / (390529632568359375 * 2 ^ 520)), ((1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G029082P05AtanValue : QI := ⟨((-1088057053597 : Rat) / 1099511627776), ((-1088057053595 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ee819fcd95e74eba : q11EdgeS005G029082P05AtanSeries.lo = N3.frac (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_538bcce439e29378 : q11EdgeS005G029082P05AtanSeries.hi = N3.frac (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanSeries_exact : atser q11EdgeS005G029082P05AtanRatio = q11EdgeS005G029082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P05AtanRatio q11EdgeS005G029082P05AtanDown q11EdgeS005G029082P05AtanUp q11EdgeS005G029082P05AtanH0 q11EdgeS005G029082P05AtanP6 q11EdgeS005G029082P05AtanSeries
    q11EdgeS005G029082P05AtanDown_exact q11EdgeS005G029082P05AtanUp_exact q11EdgeS005G029082P05AtanH0_exact q11EdgeS005G029082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P05AtanDown = N3.frac (-68573883059) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P05AtanUp = N3.frac (-34286941529) (549755813888) := by simp only [q11EdgeS005G029082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P05AtanH0 = N3.frac (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21d734582c70f9a0
  have hBridge7 : q11EdgeS005G029082P05AtanP6 = N3.frac (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d021e7b40db6d9be
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-68573883059 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-68573883059 : Int) * (812356523324967968207365522795076273020346261825410763871393893218574944679548681489189454489050027661782491896651076808103 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-55706441232702159306772713222617959167082781286103513596356826948897291383082765513337315624828119192879787802814566054765282105627077 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanH0) = N3.frac (-55706441232702159306772713222617959167082781286103513596356826948897291383082765513337315624828119192879787802814566054765282105627077) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G029082P05AtanDown) = N3.frac (68573883059) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-68573883059) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (68573883059 : Int) * (10811971937576673806567558993217586646449102167498801569819700552524131421991661647679242929961803709080105555913765167618705480881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (741418899284572477457752176583986560835800709629606249371461769403187475407203586701051663420853254883171614854606718492672643146896054294979 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G029082P05AtanDown) * q11EdgeS005G029082P05AtanP6) = N3.frac (741418899284572477457752176583986560835800709629606249371461769403187475407203586701051663420853254883171614854606718492672643146896054294979) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (741418899284572477457752176583986560835800709629606249371461769403187475407203586701051663420853254883171614854606718492672643146896054294979 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (741418899284572477457752176583986560835800709629606249371461769403187475407203586701051663420853254883171614854606718492672643146896054294979 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G029082P05AtanDown) * q11EdgeS005G029082P05AtanP6) / (13 : Rat)) = N3.frac (741418899284572477457752176583986560835800709629606249371461769403187475407203586701051663420853254883171614854606718492672643146896054294979) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-55706441232702159306772713222617959167082781286103513596356826948897291383082765513337315624828119192879787802814566054765282105627077 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (741418899284572477457752176583986560835800709629606249371461769403187475407203586701051663420853254883171614854606718492672643146896054294979 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanH0) - (((-q11EdgeS005G029082P05AtanDown) * q11EdgeS005G029082P05AtanP6) / (13 : Rat))) = N3.frac (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-55706441232702159306772713222617959167082781286103513596356826948897291383082765513337315624828119192879787802814566054765282105627077 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (741418899284572477457752176583986560835800709629606249371461769403187475407203586701051663420853254883171614854606718492672643146896054294979 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-875484416625761976260919178380118163737216860347169273330635563505097536773490607089014380976853707617144244998288582098442140919969676564261454009723058539791 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanH0) + (((-q11EdgeS005G029082P05AtanDown) * q11EdgeS005G029082P05AtanP6) / (13 : Rat))) = N3.frac (-875484416625761976260919178380118163737216860347169273330635563505097536773490607089014380976853707617144244998288582098442140919969676564261454009723058539791) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-34286941529 : Int) * 1099511627776 - (-68573883059 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G029082P05AtanUp - q11EdgeS005G029082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-875484416625761976260919178380118163737216860347169273330635563505097536773490607089014380976853707617144244998288582098442140919969676564261454009723058539791 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanH0) + (((-q11EdgeS005G029082P05AtanDown) * q11EdgeS005G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P05AtanUp - q11EdgeS005G029082P05AtanDown)) = N3.frac (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G029082P05AtanSeries.lo = N3.frac (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee819fcd95e74eba
  have hBridge53 : q11EdgeS005G029082P05AtanSeries.hi = N3.frac (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_538bcce439e29378
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanH0) - (((-q11EdgeS005G029082P05AtanDown) * q11EdgeS005G029082P05AtanP6) / (13 : Rat))) = q11EdgeS005G029082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G029082P05AtanDown * q11EdgeS005G029082P05AtanH0) + (((-q11EdgeS005G029082P05AtanDown) * q11EdgeS005G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P05AtanUp - q11EdgeS005G029082P05AtanDown)) = q11EdgeS005G029082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_25603be013bf235b : q11EdgeS005G029082P05AtanShifted.lo = N3.frac (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa2baec401dccf3b : q11EdgeS005G029082P05AtanShifted.hi = N3.frac (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanShifted_exact : atanS q11EdgeS005G029082P05AtanReduced = q11EdgeS005G029082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P05AtanReduced q11EdgeS005G029082P05AtanRatio q11EdgeS005G029082P05AtanIndex q11EdgeS005G029082P05AtanSeries q11EdgeS005G029082P05AtanShifted
    q11EdgeS005G029082P05AtanIndex_exact q11EdgeS005G029082P05AtanRatio_exact q11EdgeS005G029082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P05AtanSeries.lo = N3.frac (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee819fcd95e74eba
  have hBridge9 : q11EdgeS005G029082P05AtanSeries.hi = N3.frac (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_538bcce439e29378
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-875484416625762443354825727660778962121088108258702599885082630157034640794405331097123887515113329279692200135839158496559499322202326948026636554237264376561 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G029082P05AtanSeries.lo) = N3.frac (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-875484416612978415947375190192610523081213844325128763936422506642329289023824709818547440762461054125099245376389090815499980799212817103854768481393800269071 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G029082P05AtanSeries.hi) = N3.frac (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P05AtanShifted.lo = N3.frac (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25603be013bf235b
  have hBridge21 : q11EdgeS005G029082P05AtanShifted.hi = N3.frac (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa2baec401dccf3b
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G029082P05AtanSeries.lo) = q11EdgeS005G029082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G029082P05AtanSeries.hi) = q11EdgeS005G029082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fac92848d1910f21 : q11EdgeS005G029082P05AtanPositive.lo = N3.frac (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78562c65ef52388a : q11EdgeS005G029082P05AtanPositive.hi = N3.frac (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P05AtanPositive_exact : atanP q11EdgeS005G029082P05AtanMagnitude = q11EdgeS005G029082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P05AtanMagnitude q11EdgeS005G029082P05AtanReduced q11EdgeS005G029082P05AtanShifted q11EdgeS005G029082P05AtanPositive
    q11EdgeS005G029082P05AtanReduced_exact q11EdgeS005G029082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P05AtanMagnitude = N3.frac (826641812107293307) (543025324125000000) := by simp only [q11EdgeS005G029082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 543025324125000000 < (826641812107293307 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082P05AtanShifted.lo = N3.frac (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25603be013bf235b
  have hBridge24 : q11EdgeS005G029082P05AtanShifted.hi = N3.frac (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa2baec401dccf3b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (779090583638205083974655605965131217738757085337699349739339593104941496129032018334969895096875024770414596359818629995064745806436062151286206460092859304996693426392708641 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P05AtanShifted.hi) = N3.frac (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (779090583636985904113443236935391278770928362782568106170821975660736329350818919311984546736750534421473375539992084672419984461472648254629895869036714215303982042294077919 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P05AtanShifted.lo) = N3.frac (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082P05AtanPositive.lo = N3.frac (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fac92848d1910f21
  have hBridge46 : q11EdgeS005G029082P05AtanPositive.hi = N3.frac (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78562c65ef52388a
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P05AtanShifted.hi) = q11EdgeS005G029082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P05AtanShifted.lo) = q11EdgeS005G029082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082P05AtanValue_exact : atanI q11EdgeS005G029082P05AtanArgument = q11EdgeS005G029082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P05AtanArgument q11EdgeS005G029082P05AtanMagnitude q11EdgeS005G029082P05AtanPositive q11EdgeS005G029082P05AtanValue
    q11EdgeS005G029082P05AtanMagnitude_exact q11EdgeS005G029082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P05AtanArgument = N3.frac (-826641812107293307) (543025324125000000) := by simp only [q11EdgeS005G029082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-826641812107293307 : Int) * 1 < (0 : Int) * 543025324125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P05AtanPositive.lo = N3.frac (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fac92848d1910f21
  have hBridge10 : q11EdgeS005G029082P05AtanPositive.hi = N3.frac (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78562c65ef52388a
  have hBridge11 : (-q11EdgeS005G029082P05AtanPositive.hi) = N3.frac (-1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-1088057053597 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (-1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51287260582889295988248742762303637093220976711401954416628721820068646811842595854262485043398169127761407857455120626422491116205339333360589474916280292944283996440756224 rfl
  have hInt14 : (-1326488778041241089527165269231130476883326626206406999264958174080592950731530088183156464275014159592075285973850030853912748338799630573225455734524162867289519002685716001 : Int) * 1099511627776 < ((-1088057053597 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1289166193350580799782152438088598215739493941143233076876779093415298142815871634370436617764059583225526689292780728451851975439334729121977442572933191707055716003559243775 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P05AtanPositive.hi)) = N3.frac (-1088057053597) 1099511627776 := root129_rdn_cert (-1088057053597 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P05AtanPositive.lo) = N3.frac (-1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-1088057053595 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (-1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51336247771969632394173285431315892809183861021267346313036134426381564490413937208351147385293002364792596394570382965621523451079512271692974893325369732452850070093561855 rfl
  have hInt19 : (-1326488778040021909659250632931723187436645897747021246432276982047114608796849950083994281966751098092010569639986196769501546508085037431177772810690317435320117458347837919 : Int) * 1099511627776 ≤ (-1088057053595 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1289117206161500463376227895419585960023531056833367684980371680808985225137300293016347955422164749988495500755665466112652943104460556183645057154524102267547149929906438144 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P05AtanPositive.lo)) = N3.frac (-1088057053595) 1099511627776 := root129_rup_cert (-1088057053595 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P05AtanValue.lo = N3.frac (-1088057053597) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P05AtanValue.hi = N3.frac (-1088057053595) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1088057053597 : Int) * 1099511627776 = (-1088057053597 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P05AtanPositive.hi)) = q11EdgeS005G029082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1088057053595 : Int) * 1099511627776 = (-1088057053595 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P05AtanPositive.lo)) = q11EdgeS005G029082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P05 : EV := ⟨⟨((152274078417 : Rat) / 549755813888), ((304548156837 : Rat) / 1099511627776)⟩, ⟨((60555608147 : Rat) / 2199023255552), ((60555608149 : Rat) / 2199023255552)⟩, ⟨((-1088057053597 : Rat) / 1099511627776), ((-1088057053595 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082P05AtU_exact : edge q11EdgeS005G029082P05U q11EdgeS005G029082Y = q11EdgeS005G029082P05 := by
  refine q11Edge082_exact q11EdgeS005G029082P05U q11EdgeS005G029082Y q11EdgeS005G029082P05LogArgument q11EdgeS005G029082P05AtanArgument q11EdgeS005G029082P05LogValue q11EdgeS005G029082P05AtanValue q11EdgeS005G029082P05
    q11EdgeS005G029082P05LogArgument_exact q11EdgeS005G029082P05AtanArgument_exact q11EdgeS005G029082P05LogValue_exact q11EdgeS005G029082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P05U = N3.frac (-826641812107293307) (962182317701222500) := by simp only [q11EdgeS005G029082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (962182317701222500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-826641812107293307 : Int) * 1 < (0 : Int) * 962182317701222500 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P05LogValue.lo = N3.frac (60555608147) (1099511627776) := by simp only [q11EdgeS005G029082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P05LogValue.hi = N3.frac (60555608149) (1099511627776) := by simp only [q11EdgeS005G029082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (60555608147 : Int) * (2199023255552 : Int) = (60555608147 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.lo) = N3.frac (60555608147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (60555608149 : Int) * (2199023255552 : Int) = (60555608149 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.hi) = N3.frac (60555608149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P05AtanValue.lo = N3.frac (-1088057053597) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P05AtanValue.hi = N3.frac (-1088057053595) (1099511627776) := by simp only [q11EdgeS005G029082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((60555608149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2138467647403 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2138467647403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-826641812107293307 : Int) * (-2138467647403 : Int) * (2115861292705911058800312320000 : Int) = (1767746771182036280038377831721 : Int) * 962182317701222500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.hi) - (1 : Rat))) = N3.frac (1767746771182036280038377831721) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-1088057053597 : Int) * (26448266158823888235003904 : Int) = (-14771063354900085553190625 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.lo) = N3.frac (-14771063354900085553190625) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1767746771182036280038377831721 : Int) * 26448266158823888235003904 + (-14771063354900085553190625 : Int) * 2115861292705911058800312320000) * (2115861292705911058800312320000 : Int) = (586061702790029435783127831721 : Int) * 2115861292705911058800312320000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.lo)) = N3.frac (586061702790029435783127831721) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((60555608147 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2138467647405 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2138467647405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-826641812107293307 : Int) * (-2138467647405 : Int) * (423172258541182211760062464000 : Int) = (353549354236737912732518483667 : Int) * 962182317701222500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.lo) - (1 : Rat))) = N3.frac (353549354236737912732518483667) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-1088057053595 : Int) * (26448266158823888235003904 : Int) = (-14771063354872934286984375 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.hi) = N3.frac (-14771063354872934286984375) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((353549354236737912732518483667 : Int) * 26448266158823888235003904 + (-14771063354872934286984375 : Int) * 423172258541182211760062464000) * (423172258541182211760062464000 : Int) = (117212340558770964140768483667 : Int) * 423172258541182211760062464000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.hi)) = N3.frac (117212340558770964140768483667) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2115861292705911058800312320000 : Nat) := by decide +kernel
  have hInt79 : (304548156834 : Int) * 2115861292705911058800312320000 ≤ (586061702790029435783127831721 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (586061702790029435783127831721 : Int) * 1099511627776 < ((304548156834 : Int)+1) * 2115861292705911058800312320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.lo))) = N3.frac (304548156834) 1099511627776 := root129_rdn_cert (304548156834 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (423172258541182211760062464000 : Nat) := by decide +kernel
  have hInt83 : ((304548156837 : Int)-1) * 423172258541182211760062464000 < (117212340558770964140768483667 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (117212340558770964140768483667 : Int) * 1099511627776 ≤ (304548156837 : Int) * 423172258541182211760062464000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.hi))) = N3.frac (304548156837) 1099511627776 := root129_rup_cert (304548156837 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P05.g.lo = N3.frac (152274078417) (549755813888) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (304548156834 : Int) * 549755813888 = (152274078417 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.lo))) = q11EdgeS005G029082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P05.g.hi = N3.frac (304548156837) (1099511627776) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (304548156837 : Int) * 1099511627776 = (304548156837 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P05AtanValue.hi))) = q11EdgeS005G029082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P05.l.lo = N3.frac (60555608147) (2199023255552) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (60555608147 : Int) * 2199023255552 = (60555608147 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.lo) = q11EdgeS005G029082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P05.l.hi = N3.frac (60555608149) (2199023255552) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (60555608149 : Int) * 2199023255552 = (60555608149 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P05LogValue.hi) = q11EdgeS005G029082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P05.a.lo = N3.frac (-1088057053597) (1099511627776) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1088057053597 : Int) * 1099511627776 = (-1088057053597 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P05AtanValue.lo = q11EdgeS005G029082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P05.a.hi = N3.frac (-1088057053595) (1099511627776) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1088057053595 : Int) * 1099511627776 = (-1088057053595 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P05AtanValue.hi = q11EdgeS005G029082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P05_exact : edge (q11EdgeS005G029082X - pinnedEdge 5) q11EdgeS005G029082Y = q11EdgeS005G029082P05 := by
  rw [q11EdgeS005G029082P05U_exact]
  exact q11EdgeS005G029082P05AtU_exact

end Li2Lean.P0.Q11Data
end
