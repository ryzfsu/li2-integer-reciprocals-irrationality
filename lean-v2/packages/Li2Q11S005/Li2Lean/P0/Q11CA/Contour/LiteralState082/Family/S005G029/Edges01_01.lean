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

def q11EdgeS005G029082P01U : Rat := ((-345550653256682057 : Rat) / 962182317701222500)
def q11EdgeS005G029082P01LogArgument : Rat := ((414281756607181020900977120385751249 : Rat) / 925794812496896269056777994506250000)
def q11EdgeS005G029082P01AtanArgument : Rat := ((-345550653256682057 : Rat) / 543025324125000000)
theorem q11EdgeS005G029082P01U_exact : q11EdgeS005G029082X - pinnedEdge 1 = q11EdgeS005G029082P01U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (12 : Int) * 1924364635402445000) * (962182317701222500 : Int) = (-345550653256682057 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 1) = N3.frac (-345550653256682057) (962182317701222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P01U = N3.frac (-345550653256682057) (962182317701222500) := by simp only [q11EdgeS005G029082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-345550653256682057 : Int) * 962182317701222500 = (-345550653256682057 : Int) * 962182317701222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 1) = q11EdgeS005G029082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P01LogArgument_exact : q11EdgeS005G029082P01U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P01LogArgument := by
  have hBridge1 : q11EdgeS005G029082P01U = N3.frac (-345550653256682057) (962182317701222500) := by simp only [q11EdgeS005G029082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345550653256682057 : Int) * (-345550653256682057 : Int) * (925794812496896269056777994506250000 : Int) = (119405253966119713885352120385751249 : Int) * 962182317701222500 * 962182317701222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01U * q11EdgeS005G029082P01U) = N3.frac (119405253966119713885352120385751249) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01U ^ 2) = (q11EdgeS005G029082P01U * q11EdgeS005G029082P01U) := pow_two q11EdgeS005G029082P01U
  have hBridge8 : (q11EdgeS005G029082P01U ^ 2) = N3.frac (119405253966119713885352120385751249) (925794812496896269056777994506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((119405253966119713885352120385751249 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 925794812496896269056777994506250000) * (925794812496896269056777994506250000 : Int) = (414281756607181020900977120385751249 : Int) * 925794812496896269056777994506250000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P01U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (414281756607181020900977120385751249) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P01LogArgument = N3.frac (414281756607181020900977120385751249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (414281756607181020900977120385751249 : Int) * 925794812496896269056777994506250000 = (414281756607181020900977120385751249 : Int) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P01U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P01AtanArgument_exact : q11EdgeS005G029082P01U / q11EdgeS005G029082Y = q11EdgeS005G029082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P01U = N3.frac (-345550653256682057) (962182317701222500) := by simp only [q11EdgeS005G029082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-345550653256682057 : Int) * 384872927080489 * (543025324125000000 : Int) = (-345550653256682057 : Int) * 962182317701222500 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P01U / q11EdgeS005G029082Y) = N3.frac (-345550653256682057) (543025324125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P01AtanArgument = N3.frac (-345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-345550653256682057 : Int) * 543025324125000000 = (-345550653256682057 : Int) * 543025324125000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P01U / q11EdgeS005G029082Y) = q11EdgeS005G029082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P01LogK : Int := -1
def q11EdgeS005G029082P01LogDown : Rat := ((984035776429 : Rat) / 1099511627776)
def q11EdgeS005G029082P01LogUp : Rat := ((492017888215 : Rat) / 549755813888)
def q11EdgeS005G029082P01LogY : Rat := ((-115475851347 : Rat) / 2083547404205)
theorem q11EdgeS005G029082P01LogK_exact : logRed q11EdgeS005G029082P01LogArgument = q11EdgeS005G029082P01LogK := by
  have hBridge1 : q11EdgeS005G029082P01LogArgument = N3.frac (414281756607181020900977120385751249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (925794812496896269056777994506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-440102199165033810383062433271688751 : Int) * 414281756607181020900977120385751249 + (196940304369425156042657639869735206 : Int) * 925794812496896269056777994506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P01LogArgument.num = (414281756607181020900977120385751249 : Int) ∧ q11EdgeS005G029082P01LogArgument.den = (925794812496896269056777994506250000 : Nat) := N3.canonical hInt2 (-440102199165033810383062433271688751) (196940304369425156042657639869735206) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 414281756607181020900977120385751249 := by decide +kernel
  have hInt6 : (414281756607181020900977120385751249 : Nat) < 2 ^ (118 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 414281756607181020900977120385751249 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 925794812496896269056777994506250000 := by decide +kernel
  have hInt9 : (925794812496896269056777994506250000 : Nat) < 2 ^ (119 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 925794812496896269056777994506250000 = 119 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (462897406248448134528388997253125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (414281756607181020900977120385751249 : Int) * 2 * (462897406248448134528388997253125000 : Int) = (414281756607181020900977120385751249 : Int) * 925794812496896269056777994506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082P01LogArgument / pow2z (-1 : Int)) = N3.frac (414281756607181020900977120385751249) (462897406248448134528388997253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (462897406248448134528388997253125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (414281756607181020900977120385751249 : Int) * 3 ≤ (4 : Int) * 462897406248448134528388997253125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (462897406248448134528388997253125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 462897406248448134528388997253125000 ≤ (414281756607181020900977120385751249 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (118 : Int) - 119 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 414281756607181020900977120385751249 : Int) - (Nat.log2 925794812496896269056777994506250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G029082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G029082P01LogDown_exact : rdn (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK) = q11EdgeS005G029082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G029082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G029082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G029082P01LogArgument = N3.frac (414281756607181020900977120385751249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (462897406248448134528388997253125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (414281756607181020900977120385751249 : Int) * 2 * (462897406248448134528388997253125000 : Int) = (414281756607181020900977120385751249 : Int) * 925794812496896269056777994506250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK) = N3.frac (414281756607181020900977120385751249) (462897406248448134528388997253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (462897406248448134528388997253125000 : Nat) := by decide +kernel
  have hInt18 : (984035776429 : Int) * 462897406248448134528388997253125000 ≤ (414281756607181020900977120385751249 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (414281756607181020900977120385751249 : Int) * 1099511627776 < ((984035776429 : Int)+1) * 462897406248448134528388997253125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK)) = N3.frac (984035776429) 1099511627776 := root129_rdn_cert (984035776429 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P01LogDown = N3.frac (984035776429) (1099511627776) := by simp only [q11EdgeS005G029082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (984035776429 : Int) * 1099511627776 = (984035776429 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK)) = q11EdgeS005G029082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G029082P01LogUp_exact : rup (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK) = q11EdgeS005G029082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G029082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G029082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G029082P01LogArgument = N3.frac (414281756607181020900977120385751249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (462897406248448134528388997253125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (414281756607181020900977120385751249 : Int) * 2 * (462897406248448134528388997253125000 : Int) = (414281756607181020900977120385751249 : Int) * 925794812496896269056777994506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK) = N3.frac (414281756607181020900977120385751249) (462897406248448134528388997253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (462897406248448134528388997253125000 : Nat) := by decide +kernel
  have hInt25 : ((984035776430 : Int)-1) * 462897406248448134528388997253125000 < (414281756607181020900977120385751249 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (414281756607181020900977120385751249 : Int) * 1099511627776 ≤ (984035776430 : Int) * 462897406248448134528388997253125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK)) = N3.frac (984035776430) 1099511627776 := root129_rup_cert (984035776430 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G029082P01LogUp = N3.frac (492017888215) (549755813888) := by simp only [q11EdgeS005G029082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (984035776430 : Int) * 549755813888 = (492017888215 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G029082P01LogArgument / pow2z q11EdgeS005G029082P01LogK)) = q11EdgeS005G029082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G029082P01LogY_exact : logCoordinate q11EdgeS005G029082P01LogDown = q11EdgeS005G029082P01LogY := by
  have hBridge1 : q11EdgeS005G029082P01LogDown = N3.frac (984035776429) (1099511627776) := by simp only [q11EdgeS005G029082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((984035776429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-115475851347 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P01LogDown - (1 : Rat)) = N3.frac (-115475851347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((984035776429 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2083547404205 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P01LogDown + (1 : Rat)) = N3.frac (2083547404205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-115475851347 : Int) * 1099511627776 * (2083547404205 : Int) = (-115475851347 : Int) * 1099511627776 * (2083547404205 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P01LogDown - (1 : Rat)) / (q11EdgeS005G029082P01LogDown + (1 : Rat))) = N3.frac (-115475851347) (2083547404205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P01LogDown = ((q11EdgeS005G029082P01LogDown - (1 : Rat)) / (q11EdgeS005G029082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P01LogDown = N3.frac (-115475851347) (2083547404205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-115475851347 : Int) * 2083547404205 = (-115475851347 : Int) * 2083547404205 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P01LogDown = q11EdgeS005G029082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P01LogH0 : Rat := ((118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668 : Rat) / 118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125)
def q11EdgeS005G029082P01LogH1 : Rat := ((27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581 : Rat) / 82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375)
def q11EdgeS005G029082P01LogH2 : Rat := ((1262685331355786047277168340692323772484314936348752069796711002954272975328 : Rat) / 6299571944616637611886297693068458297899362600794556817075884727388689953125)
def q11EdgeS005G029082P01LogH3 : Rat := ((207799815525273436159092832705528127118795474137767 : Rat) / 1451123143249827374883698592126988173255601523748125)
def q11EdgeS005G029082P01LogH4 : Rat := ((47872879691462160143931956 : Rat) / 429775808771369971516520475)
def q11EdgeS005G029082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P01LogP1 : Rat := ((13334672244314441714409 : Rat) / 4341169785569393651682025)
def q11EdgeS005G029082P01LogP2 : Rat := ((177813483863289949939069807919352471118219281 : Rat) / 18845755107140615258229851845805041211111708100625)
def q11EdgeS005G029082P01LogP3 : Rat := ((2371084527936666362687673607278501682565821805283900092032839319929 : Rat) / 81812622657358930024497372637252705167524189620708530091894606849203765625)
def q11EdgeS005G029082P01LogP4 : Rat := ((31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961 : Rat) / 355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625)
def q11EdgeS005G029082P01LogP5 : Rat := ((421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049 : Rat) / 1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625)
def q11EdgeS005G029082P01LogP6 : Rat := ((5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041 : Rat) / 6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625)
theorem q11EdgeS005G029082P01LogH6_exact : hsum (q11EdgeS005G029082P01LogY ^ 2) 6 0 = q11EdgeS005G029082P01LogH6 := by
  have hBridge1 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge8 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P01LogH5_exact : hsum (q11EdgeS005G029082P01LogY ^ 2) 5 1 = q11EdgeS005G029082P01LogH5 := by
  have hBridge1 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge8 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13334672244314441714409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4341169785569393651682025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH6)) = q11EdgeS005G029082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 5 0 q11EdgeS005G029082P01LogH6 q11EdgeS005G029082P01LogH5 q11EdgeS005G029082P01LogH6_exact hBridge32
theorem q11EdgeS005G029082P01LogH4_exact : hsum (q11EdgeS005G029082P01LogY ^ 2) 4 2 = q11EdgeS005G029082P01LogH4 := by
  have hBridge1 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge8 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P01LogH4 = N3.frac (47872879691462160143931956) (429775808771369971516520475) := by simp only [q11EdgeS005G029082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47752867641263330168502275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13334672244314441714409 : Int) * (1 : Int) * (47752867641263330168502275 : Int) = (13334672244314441714409 : Int) * 4341169785569393651682025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH5) = N3.frac (13334672244314441714409) (47752867641263330168502275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47752867641263330168502275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (429775808771369971516520475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47752867641263330168502275 + (13334672244314441714409 : Int) * 9) * (429775808771369971516520475 : Int) = (47872879691462160143931956 : Int) * 9 * 47752867641263330168502275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH5)) = N3.frac (47872879691462160143931956) (429775808771369971516520475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429775808771369971516520475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (429775808771369971516520475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47872879691462160143931956 : Int) * 429775808771369971516520475 = (47872879691462160143931956 : Int) * 429775808771369971516520475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH5)) = q11EdgeS005G029082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 4 1 q11EdgeS005G029082P01LogH5 q11EdgeS005G029082P01LogH4 q11EdgeS005G029082P01LogH5_exact hBridge32
theorem q11EdgeS005G029082P01LogH3_exact : hsum (q11EdgeS005G029082P01LogY ^ 2) 3 3 = q11EdgeS005G029082P01LogH3 := by
  have hBridge1 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge8 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P01LogH3 = N3.frac (207799815525273436159092832705528127118795474137767) (1451123143249827374883698592126988173255601523748125) := by simp only [q11EdgeS005G029082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P01LogH4 = N3.frac (47872879691462160143931956) (429775808771369971516520475) := by simp only [q11EdgeS005G029082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (429775808771369971516520475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (207303306178546767840528370303855453322228789106875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13334672244314441714409 : Int) * (47872879691462160143931956 : Int) * (207303306178546767840528370303855453322228789106875 : Int) = (70929906675238331223494628810381970938097861556 : Int) * 4341169785569393651682025 * 429775808771369971516520475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH4) = N3.frac (70929906675238331223494628810381970938097861556) (207303306178546767840528370303855453322228789106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (207303306178546767840528370303855453322228789106875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1451123143249827374883698592126988173255601523748125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 207303306178546767840528370303855453322228789106875 + (70929906675238331223494628810381970938097861556 : Int) * 7) * (1451123143249827374883698592126988173255601523748125 : Int) = (207799815525273436159092832705528127118795474137767 : Int) * 7 * 207303306178546767840528370303855453322228789106875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH4)) = N3.frac (207799815525273436159092832705528127118795474137767) (1451123143249827374883698592126988173255601523748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1451123143249827374883698592126988173255601523748125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1451123143249827374883698592126988173255601523748125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (207799815525273436159092832705528127118795474137767 : Int) * 1451123143249827374883698592126988173255601523748125 = (207799815525273436159092832705528127118795474137767 : Int) * 1451123143249827374883698592126988173255601523748125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH4)) = q11EdgeS005G029082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 3 2 q11EdgeS005G029082P01LogH4 q11EdgeS005G029082P01LogH3 q11EdgeS005G029082P01LogH4_exact hBridge32
theorem q11EdgeS005G029082P01LogH2_exact : hsum (q11EdgeS005G029082P01LogY ^ 2) 2 4 = q11EdgeS005G029082P01LogH2 := by
  have hBridge1 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge8 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P01LogH2 = N3.frac (1262685331355786047277168340692323772484314936348752069796711002954272975328) (6299571944616637611886297693068458297899362600794556817075884727388689953125) := by simp only [q11EdgeS005G029082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P01LogH3 = N3.frac (207799815525273436159092832705528127118795474137767) (1451123143249827374883698592126988173255601523748125) := by simp only [q11EdgeS005G029082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1451123143249827374883698592126988173255601523748125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13334672244314441714409 : Int) * (207799815525273436159092832705528127118795474137767 : Int) * (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) = (2770942432458524899908802078632112904442416189840706381534057476534984703 : Int) * 4341169785569393651682025 * 1451123143249827374883698592126988173255601523748125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH3) = N3.frac (2770942432458524899908802078632112904442416189840706381534057476534984703) (6299571944616637611886297693068458297899362600794556817075884727388689953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6299571944616637611886297693068458297899362600794556817075884727388689953125 + (2770942432458524899908802078632112904442416189840706381534057476534984703 : Int) * 5) * (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) = (1262685331355786047277168340692323772484314936348752069796711002954272975328 : Int) * 5 * 6299571944616637611886297693068458297899362600794556817075884727388689953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH3)) = N3.frac (1262685331355786047277168340692323772484314936348752069796711002954272975328) (6299571944616637611886297693068458297899362600794556817075884727388689953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1262685331355786047277168340692323772484314936348752069796711002954272975328 : Int) * 6299571944616637611886297693068458297899362600794556817075884727388689953125 = (1262685331355786047277168340692323772484314936348752069796711002954272975328 : Int) * 6299571944616637611886297693068458297899362600794556817075884727388689953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH3)) = q11EdgeS005G029082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 2 3 q11EdgeS005G029082P01LogH3 q11EdgeS005G029082P01LogH2 q11EdgeS005G029082P01LogH3_exact hBridge32
theorem q11EdgeS005G029082P01LogH1_exact : hsum (q11EdgeS005G029082P01LogY ^ 2) 1 5 = q11EdgeS005G029082P01LogH1 := by
  have hBridge1 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge8 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P01LogH1 = N3.frac (27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581) (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375) := by simp only [q11EdgeS005G029082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P01LogH2 = N3.frac (1262685331355786047277168340692323772484314936348752069796711002954272975328) (6299571944616637611886297693068458297899362600794556817075884727388689953125) := by simp only [q11EdgeS005G029082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6299571944616637611886297693068458297899362600794556817075884727388689953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27347511387990376882594255041367017406949120940625526019219683815491427537388482477839133874655078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13334672244314441714409 : Int) * (1262685331355786047277168340692323772484314936348752069796711002954272975328 : Int) * (27347511387990376882594255041367017406949120940625526019219683815491427537388482477839133874655078125 : Int) = (16837495041332984033779938056593099892258157392090405378803140245138310881184033854226313679101152 : Int) * 4341169785569393651682025 * 6299571944616637611886297693068458297899362600794556817075884727388689953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH2) = N3.frac (16837495041332984033779938056593099892258157392090405378803140245138310881184033854226313679101152) (27347511387990376882594255041367017406949120940625526019219683815491427537388482477839133874655078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27347511387990376882594255041367017406949120940625526019219683815491427537388482477839133874655078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27347511387990376882594255041367017406949120940625526019219683815491427537388482477839133874655078125 + (16837495041332984033779938056593099892258157392090405378803140245138310881184033854226313679101152 : Int) * 3) * (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 : Int) = (27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581 : Int) * 3 * 27347511387990376882594255041367017406949120940625526019219683815491427537388482477839133874655078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH2)) = N3.frac (27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581) (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581 : Int) * 82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 = (27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581 : Int) * 82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH2)) = q11EdgeS005G029082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 1 4 q11EdgeS005G029082P01LogH2 q11EdgeS005G029082P01LogH1 q11EdgeS005G029082P01LogH2_exact hBridge32
theorem q11EdgeS005G029082P01LogH0_exact : hsum (q11EdgeS005G029082P01LogY ^ 2) 0 6 = q11EdgeS005G029082P01LogH0 := by
  have hBridge1 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge8 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P01LogH0 = N3.frac (118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668) (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125) := by simp only [q11EdgeS005G029082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P01LogH1 = N3.frac (27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581) (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375) := by simp only [q11EdgeS005G029082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13334672244314441714409 : Int) * (27398023873114375834695594855536796706625895412801797235356093236226842470032034579401812815692381581 : Int) * (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) = (121781222829960908959460158509600451998510003165050199810338319274063992666566730223166404211664721856622119255563284633543 : Int) * 4341169785569393651682025 * 82042534163971130647782765124101052220847362821876578057659051446474282612165447433517401623965234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH1) = N3.frac (121781222829960908959460158509600451998510003165050199810338319274063992666566730223166404211664721856622119255563284633543) (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 + (121781222829960908959460158509600451998510003165050199810338319274063992666566730223166404211664721856622119255563284633543 : Int) * 1) * (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) = (118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668 : Int) * 1 * 118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH1)) = N3.frac (118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668) (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668 : Int) * 118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 = (118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668 : Int) * 118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P01LogY ^ 2) * q11EdgeS005G029082P01LogH1)) = q11EdgeS005G029082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 0 5 q11EdgeS005G029082P01LogH1 q11EdgeS005G029082P01LogH0 q11EdgeS005G029082P01LogH1_exact hBridge32
theorem q11EdgeS005G029082P01LogP0_exact : (q11EdgeS005G029082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P01LogP0 := by
  have hBridge1 : q11EdgeS005G029082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P01LogP1_exact : (q11EdgeS005G029082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P01LogP1 := by
  have hBridge1 : q11EdgeS005G029082P01LogP1 = N3.frac (13334672244314441714409) (4341169785569393651682025) := by simp only [q11EdgeS005G029082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge10 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13334672244314441714409 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 1 * 4341169785569393651682025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P01LogP0 * (q11EdgeS005G029082P01LogY ^ 2)) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13334672244314441714409 : Int) * 4341169785569393651682025 = (13334672244314441714409 : Int) * 4341169785569393651682025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P01LogP0 * (q11EdgeS005G029082P01LogY ^ 2)) = q11EdgeS005G029082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 0 q11EdgeS005G029082P01LogP0 q11EdgeS005G029082P01LogP1 q11EdgeS005G029082P01LogP0_exact hBridge19
theorem q11EdgeS005G029082P01LogP2_exact : (q11EdgeS005G029082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P01LogP2 := by
  have hBridge1 : q11EdgeS005G029082P01LogP2 = N3.frac (177813483863289949939069807919352471118219281) (18845755107140615258229851845805041211111708100625) := by simp only [q11EdgeS005G029082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P01LogP1 = N3.frac (13334672244314441714409) (4341169785569393651682025) := by simp only [q11EdgeS005G029082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge10 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge9.trans hBridge8
  have hInt11 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18845755107140615258229851845805041211111708100625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13334672244314441714409 : Int) * (13334672244314441714409 : Int) * (18845755107140615258229851845805041211111708100625 : Int) = (177813483863289949939069807919352471118219281 : Int) * 4341169785569393651682025 * 4341169785569393651682025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P01LogP1 * (q11EdgeS005G029082P01LogY ^ 2)) = N3.frac (177813483863289949939069807919352471118219281) (18845755107140615258229851845805041211111708100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18845755107140615258229851845805041211111708100625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18845755107140615258229851845805041211111708100625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (177813483863289949939069807919352471118219281 : Int) * 18845755107140615258229851845805041211111708100625 = (177813483863289949939069807919352471118219281 : Int) * 18845755107140615258229851845805041211111708100625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P01LogP1 * (q11EdgeS005G029082P01LogY ^ 2)) = q11EdgeS005G029082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 1 q11EdgeS005G029082P01LogP1 q11EdgeS005G029082P01LogP2 q11EdgeS005G029082P01LogP1_exact hBridge19
theorem q11EdgeS005G029082P01LogP3_exact : (q11EdgeS005G029082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P01LogP3 := by
  have hBridge1 : q11EdgeS005G029082P01LogP3 = N3.frac (2371084527936666362687673607278501682565821805283900092032839319929) (81812622657358930024497372637252705167524189620708530091894606849203765625) := by simp only [q11EdgeS005G029082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P01LogP2 = N3.frac (177813483863289949939069807919352471118219281) (18845755107140615258229851845805041211111708100625) := by simp only [q11EdgeS005G029082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge10 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge9.trans hBridge8
  have hInt11 : (18845755107140615258229851845805041211111708100625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (81812622657358930024497372637252705167524189620708530091894606849203765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (177813483863289949939069807919352471118219281 : Int) * (13334672244314441714409 : Int) * (81812622657358930024497372637252705167524189620708530091894606849203765625 : Int) = (2371084527936666362687673607278501682565821805283900092032839319929 : Int) * 18845755107140615258229851845805041211111708100625 * 4341169785569393651682025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P01LogP2 * (q11EdgeS005G029082P01LogY ^ 2)) = N3.frac (2371084527936666362687673607278501682565821805283900092032839319929) (81812622657358930024497372637252705167524189620708530091894606849203765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81812622657358930024497372637252705167524189620708530091894606849203765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (81812622657358930024497372637252705167524189620708530091894606849203765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2371084527936666362687673607278501682565821805283900092032839319929 : Int) * 81812622657358930024497372637252705167524189620708530091894606849203765625 = (2371084527936666362687673607278501682565821805283900092032839319929 : Int) * 81812622657358930024497372637252705167524189620708530091894606849203765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P01LogP2 * (q11EdgeS005G029082P01LogY ^ 2)) = q11EdgeS005G029082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 2 q11EdgeS005G029082P01LogP2 q11EdgeS005G029082P01LogP3 q11EdgeS005G029082P01LogP2_exact hBridge19
theorem q11EdgeS005G029082P01LogP4_exact : (q11EdgeS005G029082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P01LogP4 := by
  have hBridge1 : q11EdgeS005G029082P01LogP4 = N3.frac (31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961) (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625) := by simp only [q11EdgeS005G029082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P01LogP3 = N3.frac (2371084527936666362687673607278501682565821805283900092032839319929) (81812622657358930024497372637252705167524189620708530091894606849203765625) := by simp only [q11EdgeS005G029082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge10 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge9.trans hBridge8
  have hInt11 : (81812622657358930024497372637252705167524189620708530091894606849203765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2371084527936666362687673607278501682565821805283900092032839319929 : Int) * (13334672244314441714409 : Int) * (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 : Int) = (31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961 : Int) * 81812622657358930024497372637252705167524189620708530091894606849203765625 * 4341169785569393651682025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P01LogP3 * (q11EdgeS005G029082P01LogY ^ 2)) = N3.frac (31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961) (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961 : Int) * 355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 = (31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961 : Int) * 355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P01LogP3 * (q11EdgeS005G029082P01LogY ^ 2)) = q11EdgeS005G029082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 3 q11EdgeS005G029082P01LogP3 q11EdgeS005G029082P01LogP4 q11EdgeS005G029082P01LogP3_exact hBridge19
theorem q11EdgeS005G029082P01LogP5_exact : (q11EdgeS005G029082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P01LogP5 := by
  have hBridge1 : q11EdgeS005G029082P01LogP5 = N3.frac (421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049) (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625) := by simp only [q11EdgeS005G029082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P01LogP4 = N3.frac (31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961) (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625) := by simp only [q11EdgeS005G029082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge10 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge9.trans hBridge8
  have hInt11 : (355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31617635043600475420392818318363747042502236179763983211740812935873751228362500400156961 : Int) * (13334672244314441714409 : Int) * (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 : Int) = (421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049 : Int) * 355162485558316582890834481056714511778560012215915922327528361240148409576473798413495245125390625 * 4341169785569393651682025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P01LogP4 * (q11EdgeS005G029082P01LogY ^ 2)) = N3.frac (421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049) (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049 : Int) * 1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 = (421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049 : Int) * 1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P01LogP4 * (q11EdgeS005G029082P01LogY ^ 2)) = q11EdgeS005G029082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 4 q11EdgeS005G029082P01LogP4 q11EdgeS005G029082P01LogP5 q11EdgeS005G029082P01LogP4_exact hBridge19
theorem q11EdgeS005G029082P01LogP6_exact : (q11EdgeS005G029082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P01LogP6 := by
  have hBridge1 : q11EdgeS005G029082P01LogP6 = N3.frac (5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041) (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625) := by simp only [q11EdgeS005G029082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P01LogP5 = N3.frac (421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049) (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625) := by simp only [q11EdgeS005G029082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge10 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge9.trans hBridge8
  have hInt11 : (1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (421610800446762892782184156962055595975749214081948987938063406772082337669917846571040195381641787349535351049 : Int) * (13334672244314441714409 : Int) * (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 : Int) = (5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041 : Int) * 1541820651273490069702652949358531156955805736709947601882670355200961252907200221802250493205406925228315840326566416015625 * 4341169785569393651682025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P01LogP5 * (q11EdgeS005G029082P01LogY ^ 2)) = N3.frac (5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041) (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041 : Int) * 6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 = (5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041 : Int) * 6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P01LogP5 * (q11EdgeS005G029082P01LogY ^ 2)) = q11EdgeS005G029082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01LogY ^ 2) 5 q11EdgeS005G029082P01LogP5 q11EdgeS005G029082P01LogP6 q11EdgeS005G029082P01LogP5_exact hBridge19
def q11EdgeS005G029082P01LogPositive : QI := ⟨((-884124239419 : Rat) / 1099511627776), ((-884124239417 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P01LogPositive_exact : logPos q11EdgeS005G029082P01LogArgument q11EdgeS005G029082P01LogK = q11EdgeS005G029082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P01LogArgument q11EdgeS005G029082P01LogK q11EdgeS005G029082P01LogDown q11EdgeS005G029082P01LogUp q11EdgeS005G029082P01LogY q11EdgeS005G029082P01LogH0 q11EdgeS005G029082P01LogP6 q11EdgeS005G029082P01LogPositive
    q11EdgeS005G029082P01LogDown_exact q11EdgeS005G029082P01LogUp_exact q11EdgeS005G029082P01LogY_exact q11EdgeS005G029082P01LogH0_exact q11EdgeS005G029082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P01LogDown = N3.frac (984035776429) (1099511627776) := by simp only [q11EdgeS005G029082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P01LogUp = N3.frac (492017888215) (549755813888) := by simp only [q11EdgeS005G029082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P01LogY = N3.frac (-115475851347) (2083547404205) := by simp only [q11EdgeS005G029082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P01LogH0 = N3.frac (118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668) (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125) := by simp only [q11EdgeS005G029082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P01LogP6 = N3.frac (5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041) (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625) := by simp only [q11EdgeS005G029082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (984035776429 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2083547404205 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-115475851347 : Int) * 1 < (0 : Int) * 2083547404205 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082P01LogY) = N3.frac (115475851347) (2083547404205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115475851347) (2083547404205))
  have hInt18 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-115475851347 : Int) * (118841971370888696276063737259116499537595551729831015544775955669748080466520983808996454381027997964436941824401177317836668 : Int) * (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 : Int) = (-13723377819809172894457368598031002121158378169362415056478594479339691164890571536583868407353655989986338886669837329246295245593791796 : Int) * 2083547404205 * 118720190148058735367104277100606899085597041726665965344965617350474016473854417078773287976816333242580319705145614033203125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0) = N3.frac (-13723377819809172894457368598031002121158378169362415056478594479339691164890571536583868407353655989986338886669837329246295245593791796) (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-13723377819809172894457368598031002121158378169362415056478594479339691164890571536583868407353655989986338886669837329246295245593791796 : Int) * (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 : Int) = (-27446755639618345788914737196062004242316756338724830112957188958679382329781143073167736814707311979972677773339674658492590491187583592 : Int) * 1 * 247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) = N3.frac (-27446755639618345788914737196062004242316756338724830112957188958679382329781143073167736814707311979972677773339674658492590491187583592) (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13945818729341159834883488056688464409847646788261801447756400585862967405996111001392846460021561321081238797549698874610059857805763259215366384316065673828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (115475851347 : Int) * (5622041838620643968937569922679216354969408256882765934945747306183095101742449853406937677585899029966653139589199487869399216565041 : Int) * (13945818729341159834883488056688464409847646788261801447756400585862967405996111001392846460021561321081238797549698874610059857805763259215366384316065673828125 : Int) = (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227 : Int) * 2083547404205 * 6693305226075399752958071458081430702567760485777462324621062861747900754427851427341528783098686782048376187187427081086290132798473051679931640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) = N3.frac (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227) (13945818729341159834883488056688464409847646788261801447756400585862967405996111001392846460021561321081238797549698874610059857805763259215366384316065673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2083547404205 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-115475851347 : Int) * (-115475851347 : Int) * (4341169785569393651682025 : Int) = (13334672244314441714409 : Int) * 2083547404205 * 2083547404205 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) = N3.frac (13334672244314441714409) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082P01LogY ^ 2) = (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogY) := pow_two q11EdgeS005G029082P01LogY
  have hBridge39 : (q11EdgeS005G029082P01LogY ^ 2) = N3.frac (13334672244314441714409) (4341169785569393651682025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4341169785569393651682025 - (13334672244314441714409 : Int) * 1) * (4341169785569393651682025 : Int) = (4327835113325079209967616 : Int) * 1 * 4341169785569393651682025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2)) = N3.frac (4327835113325079209967616) (4341169785569393651682025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13945818729341159834883488056688464409847646788261801447756400585862967405996111001392846460021561321081238797549698874610059857805763259215366384316065673828125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4341169785569393651682025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13902981675938514604470586902382775054911786220260475473055299937489521249406385991187409196266793337946153240628503914416985167946503878067111539507200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4327835113325079209967616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227 : Int) * 4341169785569393651682025 * (13902981675938514604470586902382775054911786220260475473055299937489521249406385991187409196266793337946153240628503914416985167946503878067111539507200000000000 : Int) = (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227 : Int) * 13945818729341159834883488056688464409847646788261801447756400585862967405996111001392846460021561321081238797549698874610059857805763259215366384316065673828125 * (4327835113325079209967616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))) = N3.frac (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227) (13902981675938514604470586902382775054911786220260475473055299937489521249406385991187409196266793337946153240628503914416985167946503878067111539507200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13902981675938514604470586902382775054911786220260475473055299937489521249406385991187409196266793337946153240628503914416985167946503878067111539507200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227 : Int) * (6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 : Int) = (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227 : Int) * 1 * 13902981675938514604470586902382775054911786220260475473055299937489521249406385991187409196266793337946153240628503914416985167946503878067111539507200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2)))) = N3.frac (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227) (6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G029082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G029082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G029082P01LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G029082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((492017888215 : Int) * 1099511627776 - (984035776429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082P01LogUp - q11EdgeS005G029082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (984035776429 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (984035776429 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (984035776429 : Int) = (1 : Int) * 1099511627776 * (984035776429 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P01LogUp - q11EdgeS005G029082P01LogDown) / q11EdgeS005G029082P01LogDown) = N3.frac (1) (984035776429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (107052958904726562454423519148347367922820753896005661142525809518669313620429172132143050811254308702185379952839480141010785793188079861116758854205440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-27446755639618345788914737196062004242316756338724830112957188958679382329781143073167736814707311979972677773339674658492590491187583592 : Int) * 6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 - (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227 : Int) * 247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625) * (107052958904726562454423519148347367922820753896005661142525809518669313620429172132143050811254308702185379952839480141010785793188079861116758854205440000000000 : Int) = (-11878503280399352044209264058471329459690278201916500220916803405407458714665940678936412558013469969841023335077396358223629448495856944470056054992161244883163 : Int) * 247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 * 6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) = N3.frac (-11878503280399352044209264058471329459690278201916500220916803405407458714665940678936412558013469969841023335077396358223629448495856944470056054992161244883163) (107052958904726562454423519148347367922820753896005661142525809518669313620429172132143050811254308702185379952839480141010785793188079861116758854205440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (107052958904726562454423519148347367922820753896005661142525809518669313620429172132143050811254308702185379952839480141010785793188079861116758854205440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-11878503280399352044209264058471329459690278201916500220916803405407458714665940678936412558013469969841023335077396358223629448495856944470056054992161244883163 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 107052958904726562454423519148347367922820753896005661142525809518669313620429172132143050811254308702185379952839480141010785793188079861116758854205440000000000) * (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 : Int) = (-4203220699014172835869451087795409577546570126235185180153567640294019756454308114984318856441285628884598100075561406304680416302382247659177101563818902596958947819279 : Int) * 107052958904726562454423519148347367922820753896005661142525809518669313620429172132143050811254308702185379952839480141010785793188079861116758854205440000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) + ((q11EdgeS005G029082P01LogK : Rat) * L2.hi)) = N3.frac (-4203220699014172835869451087795409577546570126235185180153567640294019756454308114984318856441285628884598100075561406304680416302382247659177101563818902596958947819279) (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-27446755639618345788914737196062004242316756338724830112957188958679382329781143073167736814707311979972677773339674658492590491187583592 : Int) * 6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 + (649210067623172046482446909914723471772898572604348668709990588438624783933174979951621476755402690207780736314313240707935273682262934472960227 : Int) * 247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625) * (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 : Int) = (-59392516401996660242695906323861489001627264142167848078203835957342312234779083846465337081120437299497696343372689792884754838240215700318133206468897388540857 : Int) * 247359144009711792694005144300522528219910104392221943223623599395555446750399777955551503169788607347624475697875155100421191775244140625 * 6951490837969257302235293451191387527455893110130237736527649968744760624703192995593704598133396668973076620314251957208492583973251939033555769753600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) = N3.frac (-59392516401996660242695906323861489001627264142167848078203835957342312234779083846465337081120437299497696343372689792884754838240215700318133206468897388540857) (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (984035776429 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-59392516401996660242695906323861489001627264142167848078203835957342312234779083846465337081120437299497696343372689792884754838240215700318133206468897388540857 : Int) * 984035776429 + (1 : Int) * 535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000) * (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 : Int) = (-59392516401452711732545113898386271680653693554306983569058471885447767761682013248552947182243122510245660552631476390562056307502430553694124110072097388540857 : Int) * 535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 * 984035776429 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) + ((q11EdgeS005G029082P01LogUp - q11EdgeS005G029082P01LogDown) / q11EdgeS005G029082P01LogDown)) = N3.frac (-59392516401452711732545113898386271680653693554306983569058471885447767761682013248552947182243122510245660552631476390562056307502430553694124110072097388540857) (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-59392516401452711732545113898386271680653693554306983569058471885447767761682013248552947182243122510245660552631476390562056307502430553694124110072097388540857 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000) * (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 : Int) = (-4203220699008859862343704298845272776471669588627594805396344506396856142026961247858122936754504640607057363973883897085275945259989165927134034241019593659648969359601 : Int) * 535264794523632812272117595741736839614103769480028305712629047593346568102145860660715254056271543510926899764197400705053928965940399305583794271027200000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) + ((q11EdgeS005G029082P01LogUp - q11EdgeS005G029082P01LogDown) / q11EdgeS005G029082P01LogDown)) + ((q11EdgeS005G029082P01LogK : Rat) * L2.lo)) = N3.frac (-4203220699008859862343704298845272776471669588627594805396344506396856142026961247858122936754504640607057363973883897085275945259989165927134034241019593659648969359601) (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-884124239419 : Int) * 5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 ≤ (-4203220699014172835869451087795409577546570126235185180153567640294019756454308114984318856441285628884598100075561406304680416302382247659177101563818902596958947819279 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-4203220699014172835869451087795409577546570126235185180153567640294019756454308114984318856441285628884598100075561406304680416302382247659177101563818902596958947819279 : Int) * 1099511627776 < ((-884124239419 : Int)+1) * 5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) + ((q11EdgeS005G029082P01LogK : Rat) * L2.hi))) = N3.frac (-884124239419) 1099511627776 := root129_rdn_cert (-884124239419 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-884124239417 : Int)-1) * 5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 < (-4203220699008859862343704298845272776471669588627594805396344506396856142026961247858122936754504640607057363973883897085275945259989165927134034241019593659648969359601 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-4203220699008859862343704298845272776471669588627594805396344506396856142026961247858122936754504640607057363973883897085275945259989165927134034241019593659648969359601 : Int) * 1099511627776 ≤ (-884124239417 : Int) * 5227195259019851682344898395915398824356482123828401422974893042903775079122518170514797402893276792098895505509740241260292275058011711968591740928000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) + ((q11EdgeS005G029082P01LogUp - q11EdgeS005G029082P01LogDown) / q11EdgeS005G029082P01LogDown)) + ((q11EdgeS005G029082P01LogK : Rat) * L2.lo))) = N3.frac (-884124239417) 1099511627776 := root129_rup_cert (-884124239417 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082P01LogPositive.lo = N3.frac (-884124239419) (1099511627776) := by simp only [q11EdgeS005G029082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082P01LogPositive.hi = N3.frac (-884124239417) (1099511627776) := by simp only [q11EdgeS005G029082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-884124239419 : Int) * 1099511627776 = (-884124239419 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) + ((q11EdgeS005G029082P01LogK : Rat) * L2.hi))) = q11EdgeS005G029082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-884124239417 : Int) * 1099511627776 = (-884124239417 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082P01LogY * q11EdgeS005G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P01LogY) * q11EdgeS005G029082P01LogP6) / ((1 : Rat) - (q11EdgeS005G029082P01LogY ^ 2))))) + ((q11EdgeS005G029082P01LogUp - q11EdgeS005G029082P01LogDown) / q11EdgeS005G029082P01LogDown)) + ((q11EdgeS005G029082P01LogK : Rat) * L2.lo))) = q11EdgeS005G029082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082P01LogValue : QI := ⟨((-884124239419 : Rat) / 1099511627776), ((-884124239417 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P01LogValue_exact : logI q11EdgeS005G029082P01LogArgument = q11EdgeS005G029082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P01LogArgument q11EdgeS005G029082P01LogK q11EdgeS005G029082P01LogPositive q11EdgeS005G029082P01LogValue q11EdgeS005G029082P01LogK_exact q11EdgeS005G029082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P01LogArgument = N3.frac (414281756607181020900977120385751249) (925794812496896269056777994506250000) := by simp only [q11EdgeS005G029082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (925794812496896269056777994506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 925794812496896269056777994506250000 < (414281756607181020900977120385751249 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P01LogPositive.lo = N3.frac (-884124239419) (1099511627776) := by simp only [q11EdgeS005G029082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P01LogPositive.hi = N3.frac (-884124239417) (1099511627776) := by simp only [q11EdgeS005G029082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P01LogValue.lo = N3.frac (-884124239419) (1099511627776) := by simp only [q11EdgeS005G029082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P01LogValue.hi = N3.frac (-884124239417) (1099511627776) := by simp only [q11EdgeS005G029082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-884124239419 : Int) * 1099511627776 = (-884124239419 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P01LogPositive.lo = q11EdgeS005G029082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-884124239417 : Int) * 1099511627776 = (-884124239417 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P01LogPositive.hi = q11EdgeS005G029082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P01AtanMagnitude : Rat := ((345550653256682057 : Rat) / 543025324125000000)
def q11EdgeS005G029082P01AtanReduced : Rat := ((345550653256682057 : Rat) / 543025324125000000)
def q11EdgeS005G029082P01AtanRatio : Rat := ((-246873359348271772 : Rat) / 3208753256270046171)
def q11EdgeS005G029082P01AtanDown : Rat := ((-21148410887 : Rat) / 274877906944)
def q11EdgeS005G029082P01AtanUp : Rat := ((-84593643547 : Rat) / 1099511627776)
def q11EdgeS005G029082P01AtanIndex : Nat := 3
theorem q11EdgeS005G029082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P01AtanArgument = q11EdgeS005G029082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P01AtanArgument = N3.frac (-345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-345550653256682057 : Int) * 1 < (0 : Int) * 543025324125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P01AtanArgument) = N3.frac (345550653256682057) (543025324125000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-345550653256682057) (543025324125000000))
  have hBridge8 : q11EdgeS005G029082P01AtanMagnitude = N3.frac (345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (345550653256682057 : Int) * 543025324125000000 = (345550653256682057 : Int) * 543025324125000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P01AtanArgument) = q11EdgeS005G029082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P01AtanMagnitude = q11EdgeS005G029082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P01AtanMagnitude = N3.frac (345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (345550653256682057 : Int) * 1 ≤ (1 : Int) * 543025324125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082P01AtanReduced = N3.frac (345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (345550653256682057 : Int) * 543025324125000000 = (345550653256682057 : Int) * 543025324125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082P01AtanMagnitude = q11EdgeS005G029082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082P01AtanIndex_exact : atIdx q11EdgeS005G029082P01AtanReduced = q11EdgeS005G029082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P01AtanReduced = N3.frac (345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 543025324125000000 ≤ (345550653256682057 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 543025324125000000 ≤ (345550653256682057 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 543025324125000000 ≤ (345550653256682057 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G029082P01AtanIndex]
theorem q11EdgeS005G029082P01AtanRatio_exact : (q11EdgeS005G029082P01AtanReduced - (q11EdgeS005G029082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P01AtanReduced * ((q11EdgeS005G029082P01AtanIndex : Rat) / 4)) = q11EdgeS005G029082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P01AtanReduced = N3.frac (345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G029082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G029082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((345550653256682057 : Int) * 4 - (3 : Int) * 543025324125000000) * (543025324125000000 : Int) = (-61718339837067943 : Int) * 543025324125000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P01AtanReduced - ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-61718339837067943) (543025324125000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (724033765500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (345550653256682057 : Int) * (3 : Int) * (724033765500000000 : Int) = (345550653256682057 : Int) * 543025324125000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P01AtanReduced * ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (345550653256682057) (724033765500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (724033765500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (724033765500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 724033765500000000 + (345550653256682057 : Int) * 1) * (724033765500000000 : Int) = (1069584418756682057 : Int) * 1 * 724033765500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P01AtanReduced * ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1069584418756682057) (724033765500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (543025324125000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (724033765500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3208753256270046171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1069584418756682057 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-61718339837067943 : Int) * 724033765500000000 * (3208753256270046171 : Int) = (-246873359348271772 : Int) * 543025324125000000 * (1069584418756682057 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P01AtanReduced - ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P01AtanReduced * ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-246873359348271772) (3208753256270046171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P01AtanRatio = N3.frac (-246873359348271772) (3208753256270046171) := by simp only [q11EdgeS005G029082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3208753256270046171 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3208753256270046171 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-246873359348271772 : Int) * 3208753256270046171 = (-246873359348271772 : Int) * 3208753256270046171 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P01AtanReduced - ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P01AtanReduced * ((q11EdgeS005G029082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P01AtanDown_exact : rdn q11EdgeS005G029082P01AtanRatio = q11EdgeS005G029082P01AtanDown := by
  have hBridge1 : q11EdgeS005G029082P01AtanRatio = N3.frac (-246873359348271772) (3208753256270046171) := by simp only [q11EdgeS005G029082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3208753256270046171 : Nat) := by decide +kernel
  have hInt3 : (-84593643548 : Int) * 3208753256270046171 ≤ (-246873359348271772 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-246873359348271772 : Int) * 1099511627776 < ((-84593643548 : Int)+1) * 3208753256270046171 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P01AtanRatio) = N3.frac (-84593643548) 1099511627776 := root129_rdn_cert (-84593643548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-84593643548 : Int) * 274877906944 = (-21148410887 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P01AtanRatio) = q11EdgeS005G029082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P01AtanUp_exact : rup q11EdgeS005G029082P01AtanRatio = q11EdgeS005G029082P01AtanUp := by
  have hBridge1 : q11EdgeS005G029082P01AtanRatio = N3.frac (-246873359348271772) (3208753256270046171) := by simp only [q11EdgeS005G029082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3208753256270046171 : Nat) := by decide +kernel
  have hInt3 : ((-84593643547 : Int)-1) * 3208753256270046171 < (-246873359348271772 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-246873359348271772 : Int) * 1099511627776 ≤ (-84593643547 : Int) * 3208753256270046171 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P01AtanRatio) = N3.frac (-84593643547) 1099511627776 := root129_rup_cert (-84593643547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P01AtanUp = N3.frac (-84593643547) (1099511627776) := by simp only [q11EdgeS005G029082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-84593643547 : Int) * 1099511627776 = (-84593643547 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P01AtanRatio) = q11EdgeS005G029082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P01AtanH0 : Rat := ((8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G029082P01AtanH1 : Rat := ((37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G029082P01AtanH2 : Rat := ((297673758243104186013108434308914786239830448903163448580602079378607253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G029082P01AtanH3 : Rat := ((562600577323735537658527981524594670145286790879 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G029082P01AtanH4 : Rat := ((827111203437649136469575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G029082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P01AtanP1 : Rat := ((447255283045380126769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G029082P01AtanP2 : Rat := ((200037288212003091883349297159570510379361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G029082P01AtanP3 : Rat := ((89467733958889724354750082546041150843583902796772432461214609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G029082P01AtanP4 : Rat := ((40014916675211991140865322489113020923445368883987434566244233101163756632134768321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G029082P01AtanP5 : Rat := ((17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G029082P01AtanP6 : Rat := ((8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G029082P01AtanH6_exact : hsum (-q11EdgeS005G029082P01AtanDown ^ 2) 6 0 = q11EdgeS005G029082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge8 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (-447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P01AtanH5_exact : hsum (-q11EdgeS005G029082P01AtanDown ^ 2) 5 1 = q11EdgeS005G029082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge8 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (-447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-447255283045380126769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH6)) = q11EdgeS005G029082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P01AtanDown ^ 2) 5 0 q11EdgeS005G029082P01AtanH6 q11EdgeS005G029082P01AtanH5 q11EdgeS005G029082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b4c6109da4ce1e4 : q11EdgeS005G029082P01AtanH4 = N3.frac (827111203437649136469575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanH4_exact : hsum (-q11EdgeS005G029082P01AtanDown ^ 2) 4 2 = q11EdgeS005G029082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge8 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (-447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P01AtanH4 = N3.frac (827111203437649136469575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b4c6109da4ce1e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-447255283045380126769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-447255283045380126769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH5) = N3.frac (-447255283045380126769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-447255283045380126769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827111203437649136469575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH5)) = N3.frac (827111203437649136469575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827111203437649136469575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827111203437649136469575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH5)) = q11EdgeS005G029082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P01AtanDown ^ 2) 4 1 q11EdgeS005G029082P01AtanH5 q11EdgeS005G029082P01AtanH4 q11EdgeS005G029082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bf8ffb3c16e8646f : q11EdgeS005G029082P01AtanH3 = N3.frac (562600577323735537658527981524594670145286790879) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanH3_exact : hsum (-q11EdgeS005G029082P01AtanDown ^ 2) 3 3 = q11EdgeS005G029082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge8 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (-447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P01AtanH3 = N3.frac (562600577323735537658527981524594670145286790879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bf8ffb3c16e8646f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P01AtanH4 = N3.frac (827111203437649136469575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b4c6109da4ce1e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-447255283045380126769 : Int) * (827111203437649136469575 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-369929855403510748650466053915057694611553175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH4) = N3.frac (-369929855403510748650466053915057694611553175) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-369929855403510748650466053915057694611553175 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562600577323735537658527981524594670145286790879 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH4)) = N3.frac (562600577323735537658527981524594670145286790879) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562600577323735537658527981524594670145286790879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562600577323735537658527981524594670145286790879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH4)) = q11EdgeS005G029082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P01AtanDown ^ 2) 3 2 q11EdgeS005G029082P01AtanH4 q11EdgeS005G029082P01AtanH3 q11EdgeS005G029082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c757d65dc4d50cf8 : q11EdgeS005G029082P01AtanH2 = N3.frac (297673758243104186013108434308914786239830448903163448580602079378607253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanH2_exact : hsum (-q11EdgeS005G029082P01AtanDown ^ 2) 2 4 = q11EdgeS005G029082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge8 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (-447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P01AtanH2 = N3.frac (297673758243104186013108434308914786239830448903163448580602079378607253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c757d65dc4d50cf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P01AtanH3 = N3.frac (562600577323735537658527981524594670145286790879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bf8ffb3c16e8646f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-447255283045380126769 : Int) * (562600577323735537658527981524594670145286790879 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-251626080452421606031885795191775733891641690793283817974950212939951 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH3) = N3.frac (-251626080452421606031885795191775733891641690793283817974950212939951) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-251626080452421606031885795191775733891641690793283817974950212939951 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297673758243104186013108434308914786239830448903163448580602079378607253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH3)) = N3.frac (297673758243104186013108434308914786239830448903163448580602079378607253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297673758243104186013108434308914786239830448903163448580602079378607253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297673758243104186013108434308914786239830448903163448580602079378607253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH3)) = q11EdgeS005G029082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P01AtanDown ^ 2) 2 3 q11EdgeS005G029082P01AtanH3 q11EdgeS005G029082P01AtanH2 q11EdgeS005G029082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f511efb173d1952 : q11EdgeS005G029082P01AtanH1 = N3.frac (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanH1_exact : hsum (-q11EdgeS005G029082P01AtanDown ^ 2) 1 5 = q11EdgeS005G029082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge8 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (-447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P01AtanH1 = N3.frac (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2f511efb173d1952
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P01AtanH2 = N3.frac (297673758243104186013108434308914786239830448903163448580602079378607253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c757d65dc4d50cf8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-447255283045380126769 : Int) * (297673758243104186013108434308914786239830448903163448580602079378607253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-133136160998201618398654181177870009587261535202583450398464865624582386562913796887802855557 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH2) = N3.frac (-133136160998201618398654181177870009587261535202583450398464865624582386562913796887802855557) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-133136160998201618398654181177870009587261535202583450398464865624582386562913796887802855557 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH2)) = N3.frac (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH2)) = q11EdgeS005G029082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P01AtanDown ^ 2) 1 4 q11EdgeS005G029082P01AtanH2 q11EdgeS005G029082P01AtanH1 q11EdgeS005G029082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d75cb9afc688301 : q11EdgeS005G029082P01AtanH0 = N3.frac (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanH0_exact : hsum (-q11EdgeS005G029082P01AtanDown ^ 2) 0 6 = q11EdgeS005G029082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge8 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (-447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P01AtanH0 = N3.frac (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d75cb9afc688301
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P01AtanH1 = N3.frac (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2f511efb173d1952
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-447255283045380126769 : Int) * (37511288681663101255842222140627438406643874379743918461357410638444384033063548533381380652923 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-16777122036714194298481794887594993904732906816022054110153423524777852383058714128658267670731632224462889730395787 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH1) = N3.frac (-16777122036714194298481794887594993904732906816022054110153423524777852383058714128658267670731632224462889730395787) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-16777122036714194298481794887594993904732906816022054110153423524777852383058714128658267670731632224462889730395787 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH1)) = N3.frac (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P01AtanDown ^ 2)) * q11EdgeS005G029082P01AtanH1)) = q11EdgeS005G029082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P01AtanDown ^ 2) 0 5 q11EdgeS005G029082P01AtanH1 q11EdgeS005G029082P01AtanH0 q11EdgeS005G029082P01AtanH1_exact hBridge33
theorem q11EdgeS005G029082P01AtanP0_exact : (q11EdgeS005G029082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_15b94599f3d3cbb6 : q11EdgeS005G029082P01AtanP1 = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanP1_exact : (q11EdgeS005G029082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P01AtanP1 = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_15b94599f3d3cbb6
  have hBridge2 : q11EdgeS005G029082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge10 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (447255283045380126769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P01AtanP0 * (q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (447255283045380126769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (447255283045380126769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P01AtanP0 * (q11EdgeS005G029082P01AtanDown ^ 2)) = q11EdgeS005G029082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01AtanDown ^ 2) 0 q11EdgeS005G029082P01AtanP0 q11EdgeS005G029082P01AtanP1 q11EdgeS005G029082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_906f3ccd461fbabe : q11EdgeS005G029082P01AtanP2 = N3.frac (200037288212003091883349297159570510379361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanP2_exact : (q11EdgeS005G029082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P01AtanP2 = N3.frac (200037288212003091883349297159570510379361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_906f3ccd461fbabe
  have hBridge2 : q11EdgeS005G029082P01AtanP1 = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_15b94599f3d3cbb6
  have hBridge3 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge10 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (447255283045380126769 : Int) * (447255283045380126769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (200037288212003091883349297159570510379361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P01AtanP1 * (q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (200037288212003091883349297159570510379361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200037288212003091883349297159570510379361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (200037288212003091883349297159570510379361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P01AtanP1 * (q11EdgeS005G029082P01AtanDown ^ 2)) = q11EdgeS005G029082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01AtanDown ^ 2) 1 q11EdgeS005G029082P01AtanP1 q11EdgeS005G029082P01AtanP2 q11EdgeS005G029082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7e5abdd5864cc4de : q11EdgeS005G029082P01AtanP3 = N3.frac (89467733958889724354750082546041150843583902796772432461214609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanP3_exact : (q11EdgeS005G029082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P01AtanP3 = N3.frac (89467733958889724354750082546041150843583902796772432461214609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e5abdd5864cc4de
  have hBridge2 : q11EdgeS005G029082P01AtanP2 = N3.frac (200037288212003091883349297159570510379361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_906f3ccd461fbabe
  have hBridge3 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge10 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200037288212003091883349297159570510379361 : Int) * (447255283045380126769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (89467733958889724354750082546041150843583902796772432461214609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P01AtanP2 * (q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (89467733958889724354750082546041150843583902796772432461214609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89467733958889724354750082546041150843583902796772432461214609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (89467733958889724354750082546041150843583902796772432461214609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P01AtanP2 * (q11EdgeS005G029082P01AtanDown ^ 2)) = q11EdgeS005G029082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01AtanDown ^ 2) 2 q11EdgeS005G029082P01AtanP2 q11EdgeS005G029082P01AtanP3 q11EdgeS005G029082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_65254f039a294de3 : q11EdgeS005G029082P01AtanP4 = N3.frac (40014916675211991140865322489113020923445368883987434566244233101163756632134768321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanP4_exact : (q11EdgeS005G029082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P01AtanP4 = N3.frac (40014916675211991140865322489113020923445368883987434566244233101163756632134768321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65254f039a294de3
  have hBridge2 : q11EdgeS005G029082P01AtanP3 = N3.frac (89467733958889724354750082546041150843583902796772432461214609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e5abdd5864cc4de
  have hBridge3 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge10 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89467733958889724354750082546041150843583902796772432461214609 : Int) * (447255283045380126769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (40014916675211991140865322489113020923445368883987434566244233101163756632134768321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P01AtanP3 * (q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (40014916675211991140865322489113020923445368883987434566244233101163756632134768321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40014916675211991140865322489113020923445368883987434566244233101163756632134768321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (40014916675211991140865322489113020923445368883987434566244233101163756632134768321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P01AtanP3 * (q11EdgeS005G029082P01AtanDown ^ 2)) = q11EdgeS005G029082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01AtanDown ^ 2) 3 q11EdgeS005G029082P01AtanP3 q11EdgeS005G029082P01AtanP4 q11EdgeS005G029082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b87606b56b4542d : q11EdgeS005G029082P01AtanP5 = N3.frac (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanP5_exact : (q11EdgeS005G029082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P01AtanP5 = N3.frac (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1b87606b56b4542d
  have hBridge2 : q11EdgeS005G029082P01AtanP4 = N3.frac (40014916675211991140865322489113020923445368883987434566244233101163756632134768321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65254f039a294de3
  have hBridge3 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge10 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40014916675211991140865322489113020923445368883987434566244233101163756632134768321 : Int) * (447255283045380126769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P01AtanP4 * (q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P01AtanP4 * (q11EdgeS005G029082P01AtanDown ^ 2)) = q11EdgeS005G029082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01AtanDown ^ 2) 4 q11EdgeS005G029082P01AtanP4 q11EdgeS005G029082P01AtanP5 q11EdgeS005G029082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_abc6c8f889d1ab2f : q11EdgeS005G029082P01AtanP6 = N3.frac (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanP6_exact : (q11EdgeS005G029082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P01AtanP6 = N3.frac (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_abc6c8f889d1ab2f
  have hBridge2 : q11EdgeS005G029082P01AtanP5 = N3.frac (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1b87606b56b4542d
  have hBridge3 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21148410887 : Int) * (-21148410887 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (447255283045380126769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P01AtanDown ^ 2) = (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanDown) := pow_two q11EdgeS005G029082P01AtanDown
  have hBridge10 : (q11EdgeS005G029082P01AtanDown ^ 2) = N3.frac (447255283045380126769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17896882883609240174073304832675881863012495307121694499570864557598219428194559976942830128499425284849 : Int) * (447255283045380126769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P01AtanP5 * (q11EdgeS005G029082P01AtanDown ^ 2)) = N3.frac (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P01AtanP5 * (q11EdgeS005G029082P01AtanDown ^ 2)) = q11EdgeS005G029082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P01AtanDown ^ 2) 5 q11EdgeS005G029082P01AtanP5 q11EdgeS005G029082P01AtanP6 q11EdgeS005G029082P01AtanP5_exact hBridge19
def q11EdgeS005G029082P01AtanSeries : QI := ⟨((-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303 : Rat) / (45045 * 2 ^ 494)), ((-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G029082P01AtanShifted : QI := ⟨((124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Rat) / (4295825958251953125 * 2 ^ 494)), ((124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G029082P01AtanPositive : QI := ⟨((124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Rat) / (4295825958251953125 * 2 ^ 494)), ((124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G029082P01AtanValue : QI := ⟨((-311554815777 : Rat) / 549755813888), ((-9736087993 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_8268e1e2dac0a864 : q11EdgeS005G029082P01AtanSeries.lo = N3.frac (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab4e4f53d34d6ff1 : q11EdgeS005G029082P01AtanSeries.hi = N3.frac (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanSeries_exact : atser q11EdgeS005G029082P01AtanRatio = q11EdgeS005G029082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P01AtanRatio q11EdgeS005G029082P01AtanDown q11EdgeS005G029082P01AtanUp q11EdgeS005G029082P01AtanH0 q11EdgeS005G029082P01AtanP6 q11EdgeS005G029082P01AtanSeries
    q11EdgeS005G029082P01AtanDown_exact q11EdgeS005G029082P01AtanUp_exact q11EdgeS005G029082P01AtanH0_exact q11EdgeS005G029082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P01AtanDown = N3.frac (-21148410887) (274877906944) := by simp only [q11EdgeS005G029082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P01AtanUp = N3.frac (-84593643547) (1099511627776) := by simp only [q11EdgeS005G029082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P01AtanH0 = N3.frac (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d75cb9afc688301
  have hBridge7 : q11EdgeS005G029082P01AtanP6 = N3.frac (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_abc6c8f889d1ab2f
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-21148410887 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-21148410887 : Int) * (8516219844869965210110697826799756370757848128944151239917398866832186268756805958905743768152782911237722484420424053 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-180104516483333423348816324395459208000282883810855067897243667176035271288188343096668706113234717999367404834601583927621865011 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanH0) = N3.frac (-180104516483333423348816324395459208000282883810855067897243667176035271288188343096668706113234717999367404834601583927621865011) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G029082P01AtanDown) = N3.frac (21148410887) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21148410887) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21148410887 : Int) * (8004475419738669589498258807042933390321832673555260318113310491163877280375992401368186788492776169409431586437091555022881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (169281935111525174641440797422410404788298066547208384307706618890941459577435589154524235173210193861992579323087868582861656074505447 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G029082P01AtanDown) * q11EdgeS005G029082P01AtanP6) = N3.frac (169281935111525174641440797422410404788298066547208384307706618890941459577435589154524235173210193861992579323087868582861656074505447) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (169281935111525174641440797422410404788298066547208384307706618890941459577435589154524235173210193861992579323087868582861656074505447 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (169281935111525174641440797422410404788298066547208384307706618890941459577435589154524235173210193861992579323087868582861656074505447 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G029082P01AtanDown) * q11EdgeS005G029082P01AtanP6) / (13 : Rat)) = N3.frac (169281935111525174641440797422410404788298066547208384307706618890941459577435589154524235173210193861992579323087868582861656074505447) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-180104516483333423348816324395459208000282883810855067897243667176035271288188343096668706113234717999367404834601583927621865011 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (169281935111525174641440797422410404788298066547208384307706618890941459577435589154524235173210193861992579323087868582861656074505447 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanH0) - (((-q11EdgeS005G029082P01AtanDown) * q11EdgeS005G029082P01AtanP6) / (13 : Rat))) = N3.frac (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-180104516483333423348816324395459208000282883810855067897243667176035271288188343096668706113234717999367404834601583927621865011 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (169281935111525174641440797422410404788298066547208384307706618890941459577435589154524235173210193861992579323087868582861656074505447 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-176908062667301571999821006611862333136796591087816387464526754875318342151660668452635612021296504029563992828821863327608658536445965860448919199882593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanH0) + (((-q11EdgeS005G029082P01AtanDown) * q11EdgeS005G029082P01AtanP6) / (13 : Rat))) = N3.frac (-176908062667301571999821006611862333136796591087816387464526754875318342151660668452635612021296504029563992828821863327608658536445965860448919199882593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-84593643547 : Int) * 274877906944 - (-21148410887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G029082P01AtanUp - q11EdgeS005G029082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-176908062667301571999821006611862333136796591087816387464526754875318342151660668452635612021296504029563992828821863327608658536445965860448919199882593 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanH0) + (((-q11EdgeS005G029082P01AtanDown) * q11EdgeS005G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P01AtanUp - q11EdgeS005G029082P01AtanDown)) = N3.frac (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G029082P01AtanSeries.lo = N3.frac (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8268e1e2dac0a864
  have hBridge53 : q11EdgeS005G029082P01AtanSeries.hi = N3.frac (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab4e4f53d34d6ff1
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanH0) - (((-q11EdgeS005G029082P01AtanDown) * q11EdgeS005G029082P01AtanP6) / (13 : Rat))) = q11EdgeS005G029082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G029082P01AtanDown * q11EdgeS005G029082P01AtanH0) + (((-q11EdgeS005G029082P01AtanDown) * q11EdgeS005G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P01AtanUp - q11EdgeS005G029082P01AtanDown)) = q11EdgeS005G029082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3d54c191432aed82 : q11EdgeS005G029082P01AtanShifted.lo = N3.frac (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d7f8857426969d9 : q11EdgeS005G029082P01AtanShifted.hi = N3.frac (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanShifted_exact : atanS q11EdgeS005G029082P01AtanReduced = q11EdgeS005G029082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P01AtanReduced q11EdgeS005G029082P01AtanRatio q11EdgeS005G029082P01AtanIndex q11EdgeS005G029082P01AtanSeries q11EdgeS005G029082P01AtanShifted
    q11EdgeS005G029082P01AtanIndex_exact q11EdgeS005G029082P01AtanRatio_exact q11EdgeS005G029082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P01AtanSeries.lo = N3.frac (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8268e1e2dac0a864
  have hBridge9 : q11EdgeS005G029082P01AtanSeries.hi = N3.frac (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab4e4f53d34d6ff1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-176908062667302745123631329481322598321522728391921570370127927029421594558529582676950483649929344882513743175465326936183367535375245091725515522630303 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G029082P01AtanSeries.lo) = N3.frac (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-176908062665206183178323687419235498517512420575818961858628499385694039686246787061719259416097894373282298120938052269320385897404937628105818580393313 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G029082P01AtanSeries.hi) = N3.frac (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P01AtanShifted.lo = N3.frac (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d54c191432aed82
  have hBridge21 : q11EdgeS005G029082P01AtanShifted.hi = N3.frac (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d7f8857426969d9
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G029082P01AtanSeries.lo) = q11EdgeS005G029082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G029082P01AtanSeries.hi) = q11EdgeS005G029082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4f944a7595f59be6 : q11EdgeS005G029082P01AtanPositive.lo = N3.frac (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa27ea28c02ba216 : q11EdgeS005G029082P01AtanPositive.hi = N3.frac (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P01AtanPositive_exact : atanP q11EdgeS005G029082P01AtanMagnitude = q11EdgeS005G029082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P01AtanMagnitude q11EdgeS005G029082P01AtanReduced q11EdgeS005G029082P01AtanShifted q11EdgeS005G029082P01AtanPositive
    q11EdgeS005G029082P01AtanReduced_exact q11EdgeS005G029082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P01AtanMagnitude = N3.frac (345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (345550653256682057 : Int) * 1 ≤ (1 : Int) * 543025324125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P01AtanShifted.lo = N3.frac (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d54c191432aed82
  have hBridge10 : q11EdgeS005G029082P01AtanShifted.hi = N3.frac (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d7f8857426969d9
  have hBridge11 : q11EdgeS005G029082P01AtanPositive.lo = N3.frac (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f944a7595f59be6
  have hBridge12 : q11EdgeS005G029082P01AtanPositive.hi = N3.frac (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa27ea28c02ba216
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G029082P01AtanShifted.lo = q11EdgeS005G029082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G029082P01AtanShifted.hi = q11EdgeS005G029082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G029082P01AtanValue_exact : atanI q11EdgeS005G029082P01AtanArgument = q11EdgeS005G029082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P01AtanArgument q11EdgeS005G029082P01AtanMagnitude q11EdgeS005G029082P01AtanPositive q11EdgeS005G029082P01AtanValue
    q11EdgeS005G029082P01AtanMagnitude_exact q11EdgeS005G029082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P01AtanArgument = N3.frac (-345550653256682057) (543025324125000000) := by simp only [q11EdgeS005G029082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (543025324125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-345550653256682057 : Int) * 1 < (0 : Int) * 543025324125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P01AtanPositive.lo = N3.frac (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f944a7595f59be6
  have hBridge10 : q11EdgeS005G029082P01AtanPositive.hi = N3.frac (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa27ea28c02ba216
  have hBridge11 : (-q11EdgeS005G029082P01AtanPositive.hi) = N3.frac (-124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-623109631554 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150751717373295534318069836064643730150549913800001129071552392964817782544211370414896218738283897117692603567389793560530728881127471242265704232418111421800477884416 rfl
  have hInt14 : (-124517150547421184187537118418698877341610759236090128854441606493741946467390391784106182145382788133213086976695709709917050869926129208845887136669518040689201269359 : Int) * 1099511627776 < ((-623109631554 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 68965725515741762654717737710408107728271341413035785757276865232564826791939164519977513156239533883704902858178583514977793094612436275893422295581888578199522115583 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P01AtanPositive.hi)) = N3.frac (-623109631554) 1099511627776 := root129_rdn_cert (-623109631554 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P01AtanPositive.lo) = N3.frac (-124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-623109631552 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 150874728562130728916492253238707927547162476367289811693083336423138772804709197995292361188563810170265519209992193907461624466919235274921633625712952909592101126143 rfl
  have hInt19 : (-124517150547221240459317938651468342642064356796430047365731617288496908546217454362529967268873685851410895563056870686449014642228062942860113937432712650077780424081 : Int) * 1099511627776 ≤ (-623109631552 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68842714326906568056295320536343910331658778845747103135745921774243836531441336939581370705959620831131987215576183168046897508820672243237492902287047090407898873856 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P01AtanPositive.lo)) = N3.frac (-623109631552) 1099511627776 := root129_rup_cert (-623109631552 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P01AtanValue.lo = N3.frac (-311554815777) (549755813888) := by simp only [q11EdgeS005G029082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P01AtanValue.hi = N3.frac (-9736087993) (17179869184) := by simp only [q11EdgeS005G029082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-623109631554 : Int) * 549755813888 = (-311554815777 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P01AtanPositive.hi)) = q11EdgeS005G029082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-623109631552 : Int) * 17179869184 = (-9736087993 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P01AtanPositive.lo)) = q11EdgeS005G029082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P01 : EV := ⟨⟨((201965367967 : Rat) / 1099511627776), ((100982683985 : Rat) / 549755813888)⟩, ⟨((-884124239419 : Rat) / 2199023255552), ((-884124239417 : Rat) / 2199023255552)⟩, ⟨((-311554815777 : Rat) / 549755813888), ((-9736087993 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G029082P01AtU_exact : edge q11EdgeS005G029082P01U q11EdgeS005G029082Y = q11EdgeS005G029082P01 := by
  refine q11Edge082_exact q11EdgeS005G029082P01U q11EdgeS005G029082Y q11EdgeS005G029082P01LogArgument q11EdgeS005G029082P01AtanArgument q11EdgeS005G029082P01LogValue q11EdgeS005G029082P01AtanValue q11EdgeS005G029082P01
    q11EdgeS005G029082P01LogArgument_exact q11EdgeS005G029082P01AtanArgument_exact q11EdgeS005G029082P01LogValue_exact q11EdgeS005G029082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P01U = N3.frac (-345550653256682057) (962182317701222500) := by simp only [q11EdgeS005G029082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-345550653256682057 : Int) * 1 < (0 : Int) * 962182317701222500 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P01LogValue.lo = N3.frac (-884124239419) (1099511627776) := by simp only [q11EdgeS005G029082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P01LogValue.hi = N3.frac (-884124239417) (1099511627776) := by simp only [q11EdgeS005G029082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-884124239419 : Int) * (2199023255552 : Int) = (-884124239419 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.lo) = N3.frac (-884124239419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-884124239417 : Int) * (2199023255552 : Int) = (-884124239417 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.hi) = N3.frac (-884124239417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P01AtanValue.lo = N3.frac (-311554815777) (549755813888) := by simp only [q11EdgeS005G029082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P01AtanValue.hi = N3.frac (-9736087993) (17179869184) := by simp only [q11EdgeS005G029082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-884124239417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3083147494969 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.hi) - (1 : Rat)) = N3.frac (-3083147494969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-345550653256682057 : Int) * (-3083147494969 : Int) * (2115861292705911058800312320000 : Int) = (1065383630973240805800040071233 : Int) * 962182317701222500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.hi) - (1 : Rat))) = N3.frac (1065383630973240805800040071233) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-311554815777 : Int) * (13224133079411944117501952 : Int) = (-4229553870500252218003125 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.lo) = N3.frac (-4229553870500252218003125) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1065383630973240805800040071233 : Int) * 13224133079411944117501952 + (-4229553870500252218003125 : Int) * 2115861292705911058800312320000) * (2115861292705911058800312320000 : Int) = (388655011693200450919540071233 : Int) * 2115861292705911058800312320000 * 13224133079411944117501952 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.lo)) = N3.frac (388655011693200450919540071233) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-884124239419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3083147494971 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3083147494971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (962182317701222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-345550653256682057 : Int) * (-3083147494971 : Int) * (2115861292705911058800312320000 : Int) = (1065383630973931907106553435347 : Int) * 962182317701222500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.lo) - (1 : Rat))) = N3.frac (1065383630973931907106553435347) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (413254158731623253671936 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-9736087993 : Int) * (413254158731623253671936 : Int) = (-132173558452708643278125 : Int) * 384872927080489 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.hi) = N3.frac (-132173558452708643278125) (413254158731623253671936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (413254158731623253671936 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1065383630973931907106553435347 : Int) * 413254158731623253671936 + (-132173558452708643278125 : Int) * 2115861292705911058800312320000) * (2115861292705911058800312320000 : Int) = (388655011696063653522553435347 : Int) * 2115861292705911058800312320000 * 413254158731623253671936 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.hi)) = N3.frac (388655011696063653522553435347) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2115861292705911058800312320000 : Nat) := by decide +kernel
  have hInt79 : (201965367967 : Int) * 2115861292705911058800312320000 ≤ (388655011693200450919540071233 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (388655011693200450919540071233 : Int) * 1099511627776 < ((201965367967 : Int)+1) * 2115861292705911058800312320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.lo))) = N3.frac (201965367967) 1099511627776 := root129_rdn_cert (201965367967 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2115861292705911058800312320000 : Nat) := by decide +kernel
  have hInt83 : ((201965367970 : Int)-1) * 2115861292705911058800312320000 < (388655011696063653522553435347 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (388655011696063653522553435347 : Int) * 1099511627776 ≤ (201965367970 : Int) * 2115861292705911058800312320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.hi))) = N3.frac (201965367970) 1099511627776 := root129_rup_cert (201965367970 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P01.g.lo = N3.frac (201965367967) (1099511627776) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (201965367967 : Int) * 1099511627776 = (201965367967 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.lo))) = q11EdgeS005G029082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P01.g.hi = N3.frac (100982683985) (549755813888) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (201965367970 : Int) * 549755813888 = (100982683985 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P01AtanValue.hi))) = q11EdgeS005G029082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P01.l.lo = N3.frac (-884124239419) (2199023255552) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-884124239419 : Int) * 2199023255552 = (-884124239419 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.lo) = q11EdgeS005G029082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P01.l.hi = N3.frac (-884124239417) (2199023255552) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-884124239417 : Int) * 2199023255552 = (-884124239417 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P01LogValue.hi) = q11EdgeS005G029082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P01.a.lo = N3.frac (-311554815777) (549755813888) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-311554815777 : Int) * 549755813888 = (-311554815777 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P01AtanValue.lo = q11EdgeS005G029082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P01.a.hi = N3.frac (-9736087993) (17179869184) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-9736087993 : Int) * 17179869184 = (-9736087993 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P01AtanValue.hi = q11EdgeS005G029082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P01_exact : edge (q11EdgeS005G029082X - pinnedEdge 1) q11EdgeS005G029082Y = q11EdgeS005G029082P01 := by
  rw [q11EdgeS005G029082P01U_exact]
  exact q11EdgeS005G029082P01AtU_exact

end Li2Lean.P0.Q11Data
end
