/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS002G025082F04U : Rat := ((34675028539729645889501 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082F04LogArgument : Rat := ((1203219777164529337414677314062143705502029001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082F04AtanArgument : Rat := ((34675028539729645889501 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082F04U_exact : q11EdgeS002G025082X + frequencyEdge 4 = q11EdgeS002G025082F04U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 2 + (9 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (34675028539729645889501 : Int) * 5032881635875131245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G025082X + frequencyEdge 4) = N3.frac (34675028539729645889501) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082F04U = N3.frac (34675028539729645889501) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34675028539729645889501 : Int) * 5032881635875131245000 = (34675028539729645889501 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X + frequencyEdge 4) = q11EdgeS002G025082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082F04LogArgument_exact : q11EdgeS002G025082F04U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082F04LogArgument := by
  have hBridge1 : q11EdgeS002G025082F04U = N3.frac (34675028539729645889501) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34675028539729645889501 : Int) * (34675028539729645889501 : Int) * (25329897560729137168116225845975250025000000 : Int) = (1202357604231065458605154814062143705502029001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082F04U * q11EdgeS002G025082F04U) = N3.frac (1202357604231065458605154814062143705502029001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04U ^ 2) = (q11EdgeS002G025082F04U * q11EdgeS002G025082F04U) := pow_two q11EdgeS002G025082F04U
  have hBridge8 : (q11EdgeS002G025082F04U ^ 2) = N3.frac (1202357604231065458605154814062143705502029001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1202357604231065458605154814062143705502029001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (1203219777164529337414677314062143705502029001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082F04U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (1203219777164529337414677314062143705502029001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082F04LogArgument = N3.frac (1203219777164529337414677314062143705502029001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1203219777164529337414677314062143705502029001 : Int) * 25329897560729137168116225845975250025000000 = (1203219777164529337414677314062143705502029001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082F04U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082F04AtanArgument_exact : q11EdgeS002G025082F04U / q11EdgeS002G025082Y = q11EdgeS002G025082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G025082F04U = N3.frac (34675028539729645889501) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34675028539729645889501 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (34675028539729645889501 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082F04U / q11EdgeS002G025082Y) = N3.frac (34675028539729645889501) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082F04AtanArgument = N3.frac (34675028539729645889501) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34675028539729645889501 : Int) * 928532677650000000000 = (34675028539729645889501 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082F04U / q11EdgeS002G025082Y) = q11EdgeS002G025082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082F04LogK : Int := 6
def q11EdgeS002G025082F04LogDown : Rat := ((408038728181 : Rat) / 549755813888)
def q11EdgeS002G025082F04LogUp : Rat := ((816077456363 : Rat) / 1099511627776)
def q11EdgeS002G025082F04LogY : Rat := ((-141717085707 : Rat) / 957794542069)
theorem q11EdgeS002G025082F04LogK_exact : logRed q11EdgeS002G025082F04LogArgument = q11EdgeS002G025082F04LogK := by
  have hBridge1 : q11EdgeS002G025082F04LogArgument = N3.frac (1203219777164529337414677314062143705502029001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8296270382109822876512528417810975113971001 : Int) * 1203219777164529337414677314062143705502029001 + (-394089102671109291594836071448834459719947111 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082F04LogArgument.num = (1203219777164529337414677314062143705502029001 : Int) ∧ q11EdgeS002G025082F04LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (8296270382109822876512528417810975113971001) (-394089102671109291594836071448834459719947111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1203219777164529337414677314062143705502029001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1203219777164529337414677314062143705502029001 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1203219777164529337414677314062143705502029001 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810556721943332389379719227071208000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1203219777164529337414677314062143705502029001 : Int) * 1 * (810556721943332389379719227071208000800000000 : Int) = (1203219777164529337414677314062143705502029001 : Int) * 25329897560729137168116225845975250025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082F04LogArgument / pow2z (5 : Int)) = N3.frac (1203219777164529337414677314062143705502029001) (810556721943332389379719227071208000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (810556721943332389379719227071208000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810556721943332389379719227071208000799999999 rfl
  have hInt41 : (4 : Int) * 810556721943332389379719227071208000800000000 < (1203219777164529337414677314062143705502029001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367432443720258454725155033901599113306087002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G025082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G025082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1203219777164529337414677314062143705502029001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G025082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G025082F04LogDown_exact : rdn (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK) = q11EdgeS002G025082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogArgument = N3.frac (1203219777164529337414677314062143705502029001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1621113443886664778759438454142416001600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203219777164529337414677314062143705502029001 : Int) * 1 * (1621113443886664778759438454142416001600000000 : Int) = (1203219777164529337414677314062143705502029001 : Int) * 25329897560729137168116225845975250025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK) = N3.frac (1203219777164529337414677314062143705502029001) (1621113443886664778759438454142416001600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1621113443886664778759438454142416001600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816077456362 : Int) * 1621113443886664778759438454142416001600000000 ≤ (1203219777164529337414677314062143705502029001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176433887940573542214967777593751981069131776 rfl
  have hInt18 : (1203219777164529337414677314062143705502029001 : Int) * 1099511627776 < ((816077456362 : Int)+1) * 1621113443886664778759438454142416001600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444679555946091236544470676548664020530868223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK)) = N3.frac (816077456362) 1099511627776 := root129_rdn_cert (816077456362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F04LogDown = N3.frac (408038728181) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816077456362 : Int) * 549755813888 = (408038728181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK)) = q11EdgeS002G025082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F04LogUp_exact : rup (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK) = q11EdgeS002G025082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogArgument = N3.frac (1203219777164529337414677314062143705502029001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1621113443886664778759438454142416001600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203219777164529337414677314062143705502029001 : Int) * 1 * (1621113443886664778759438454142416001600000000 : Int) = (1203219777164529337414677314062143705502029001 : Int) * 25329897560729137168116225845975250025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK) = N3.frac (1203219777164529337414677314062143705502029001) (1621113443886664778759438454142416001600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1621113443886664778759438454142416001600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816077456363 : Int)-1) * 1621113443886664778759438454142416001600000000 < (1203219777164529337414677314062143705502029001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176433887940573542214967777593751981069131775 rfl
  have hInt18 : (1203219777164529337414677314062143705502029001 : Int) * 1099511627776 ≤ (816077456363 : Int) * 1621113443886664778759438454142416001600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 444679555946091236544470676548664020530868224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK)) = N3.frac (816077456363) 1099511627776 := root129_rup_cert (816077456363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F04LogUp = N3.frac (816077456363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816077456363 : Int) * 1099511627776 = (816077456363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082F04LogArgument / pow2z q11EdgeS002G025082F04LogK)) = q11EdgeS002G025082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F04LogY_exact : logCoordinate q11EdgeS002G025082F04LogDown = q11EdgeS002G025082F04LogY := by
  have hBridge1 : q11EdgeS002G025082F04LogDown = N3.frac (408038728181) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408038728181 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141717085707 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082F04LogDown - (1 : Rat)) = N3.frac (-141717085707) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408038728181 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957794542069 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082F04LogDown + (1 : Rat)) = N3.frac (957794542069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141717085707 : Int) * 549755813888 * (957794542069 : Int) = (-141717085707 : Int) * 549755813888 * (957794542069 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082F04LogDown - (1 : Rat)) / (q11EdgeS002G025082F04LogDown + (1 : Rat))) = N3.frac (-141717085707) (957794542069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082F04LogDown = ((q11EdgeS002G025082F04LogDown - (1 : Rat)) / (q11EdgeS002G025082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082F04LogDown = N3.frac (-141717085707) (957794542069) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt23 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141717085707 : Int) * 957794542069 = (-141717085707 : Int) * 957794542069 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082F04LogDown = q11EdgeS002G025082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082F04LogH0 : Rat := ((251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852 : Rat) / 250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385)
def q11EdgeS002G025082F04LogH1 : Rat := ((276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249 : Rat) / 818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355)
def q11EdgeS002G025082F04LogH2 : Rat := ((60392019390278892078749244534102900348747659422489214366592908565307855712 : Rat) / 297231529980797142614029821755299839925599334877426210890638108802027766185)
def q11EdgeS002G025082F04LogH3 : Rat := ((9417705595407322867426043639489732879613255301255 : Rat) / 64800768566348749554880494136489085144433339792317)
def q11EdgeS002G025082F04LogH4 : Rat := ((10271827824420386172017012 : Rat) / 90819668096899375669275339)
def q11EdgeS002G025082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F04LogP1 : Rat := ((20083732381285183689849 : Rat) / 917370384817165410800761)
def q11EdgeS002G025082F04LogP2 : Rat := ((403356306363083034973788174337893890625642801 : Rat) / 841568422939594150063383040733624482395238179121)
def q11EdgeS002G025082F04LogP3 : Rat := ((8100900111299837732267312740614231193055296543615294426126643627049 : Rat) / 772029948002070500296181355208571012793764506175133015300358724161111081)
def q11EdgeS002G025082F04LogP4 : Rat := ((162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601 : Rat) / 708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641)
def q11EdgeS002G025082F04LogP5 : Rat := ((3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249 : Rat) / 649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801)
def q11EdgeS002G025082F04LogP6 : Rat := ((65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401 : Rat) / 596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561)
theorem q11EdgeS002G025082F04LogH6_exact : hsum (q11EdgeS002G025082F04LogY ^ 2) 6 0 = q11EdgeS002G025082F04LogH6 := by
  have hBridge1 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt2 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge6 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge8 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082F04LogH5_exact : hsum (q11EdgeS002G025082F04LogY ^ 2) 5 1 = q11EdgeS002G025082F04LogH5 := by
  have hBridge1 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt2 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge6 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge8 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20083732381285183689849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 917370384817165410800761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH6)) = q11EdgeS002G025082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 5 0 q11EdgeS002G025082F04LogH6 q11EdgeS002G025082F04LogH5 q11EdgeS002G025082F04LogH6_exact hBridge32
theorem q11EdgeS002G025082F04LogH4_exact : hsum (q11EdgeS002G025082F04LogY ^ 2) 4 2 = q11EdgeS002G025082F04LogH4 := by
  have hBridge1 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt2 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge6 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge8 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogH4 = N3.frac (10271827824420386172017012) (90819668096899375669275339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10091074232988819518808371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20083732381285183689849 : Int) * (1 : Int) * (10091074232988819518808371 : Int) = (20083732381285183689849 : Int) * 917370384817165410800761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH5) = N3.frac (20083732381285183689849) (10091074232988819518808371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10091074232988819518808371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90819668096899375669275339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10091074232988819518808371 + (20083732381285183689849 : Int) * 9) * (90819668096899375669275339 : Int) = (10271827824420386172017012 : Int) * 9 * 10091074232988819518808371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH5)) = N3.frac (10271827824420386172017012) (90819668096899375669275339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90819668096899375669275339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90819668096899375669275339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10271827824420386172017012 : Int) * 90819668096899375669275339 = (10271827824420386172017012 : Int) * 90819668096899375669275339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH5)) = q11EdgeS002G025082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 4 1 q11EdgeS002G025082F04LogH5 q11EdgeS002G025082F04LogH4 q11EdgeS002G025082F04LogH5_exact hBridge32
theorem q11EdgeS002G025082F04LogH3_exact : hsum (q11EdgeS002G025082F04LogY ^ 2) 3 3 = q11EdgeS002G025082F04LogH3 := by
  have hBridge1 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt2 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge6 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge8 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogH3 = N3.frac (9417705595407322867426043639489732879613255301255) (64800768566348749554880494136489085144433339792317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F04LogH4 = N3.frac (10271827824420386172017012) (90819668096899375669275339) := rfl
  have hInt19 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90819668096899375669275339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9257252652335535650697213448069869306347619970331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20083732381285183689849 : Int) * (10271827824420386172017012 : Int) * (9257252652335535650697213448069869306347619970331 : Int) = (22921849010255316675547170202837653323662190132 : Int) * 917370384817165410800761 * 90819668096899375669275339 := rfl
  have hBridge23 : ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH4) = N3.frac (22921849010255316675547170202837653323662190132) (9257252652335535650697213448069869306347619970331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9257252652335535650697213448069869306347619970331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64800768566348749554880494136489085144433339792317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9257252652335535650697213448069869306347619970331 + (22921849010255316675547170202837653323662190132 : Int) * 7) * (64800768566348749554880494136489085144433339792317 : Int) = (9417705595407322867426043639489732879613255301255 : Int) * 7 * 9257252652335535650697213448069869306347619970331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH4)) = N3.frac (9417705595407322867426043639489732879613255301255) (64800768566348749554880494136489085144433339792317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64800768566348749554880494136489085144433339792317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64800768566348749554880494136489085144433339792317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9417705595407322867426043639489732879613255301255 : Int) * 64800768566348749554880494136489085144433339792317 = (9417705595407322867426043639489732879613255301255 : Int) * 64800768566348749554880494136489085144433339792317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH4)) = q11EdgeS002G025082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 3 2 q11EdgeS002G025082F04LogH4 q11EdgeS002G025082F04LogH3 q11EdgeS002G025082F04LogH4_exact hBridge32
theorem q11EdgeS002G025082F04LogH2_exact : hsum (q11EdgeS002G025082F04LogY ^ 2) 2 4 = q11EdgeS002G025082F04LogH2 := by
  have hBridge1 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt2 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge6 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge8 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogH2 = N3.frac (60392019390278892078749244534102900348747659422489214366592908565307855712) (297231529980797142614029821755299839925599334877426210890638108802027766185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F04LogH3 = N3.frac (9417705595407322867426043639489732879613255301255) (64800768566348749554880494136489085144433339792317) := rfl
  have hInt19 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64800768566348749554880494136489085144433339792317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59446305996159428522805964351059967985119866975485242178127621760405553237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20083732381285183689849 : Int) * (9417705595407322867426043639489732879613255301255 : Int) * (59446305996159428522805964351059967985119866975485242178127621760405553237 : Int) = (189142678823892711188656036608586472725558489400794437693057360980460495 : Int) * 917370384817165410800761 * 64800768566348749554880494136489085144433339792317 := rfl
  have hBridge23 : ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH3) = N3.frac (189142678823892711188656036608586472725558489400794437693057360980460495) (59446305996159428522805964351059967985119866975485242178127621760405553237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59446305996159428522805964351059967985119866975485242178127621760405553237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297231529980797142614029821755299839925599334877426210890638108802027766185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59446305996159428522805964351059967985119866975485242178127621760405553237 + (189142678823892711188656036608586472725558489400794437693057360980460495 : Int) * 5) * (297231529980797142614029821755299839925599334877426210890638108802027766185 : Int) = (60392019390278892078749244534102900348747659422489214366592908565307855712 : Int) * 5 * 59446305996159428522805964351059967985119866975485242178127621760405553237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH3)) = N3.frac (60392019390278892078749244534102900348747659422489214366592908565307855712) (297231529980797142614029821755299839925599334877426210890638108802027766185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297231529980797142614029821755299839925599334877426210890638108802027766185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297231529980797142614029821755299839925599334877426210890638108802027766185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60392019390278892078749244534102900348747659422489214366592908565307855712 : Int) * 297231529980797142614029821755299839925599334877426210890638108802027766185 = (60392019390278892078749244534102900348747659422489214366592908565307855712 : Int) * 297231529980797142614029821755299839925599334877426210890638108802027766185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH3)) = q11EdgeS002G025082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 2 3 q11EdgeS002G025082F04LogH3 q11EdgeS002G025082F04LogH2 q11EdgeS002G025082F04LogH3_exact hBridge32
theorem q11EdgeS002G025082F04LogH1_exact : hsum (q11EdgeS002G025082F04LogY ^ 2) 1 5 = q11EdgeS002G025082F04LogH1 := by
  have hBridge1 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt2 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge6 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge8 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogH1 = N3.frac (276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249) (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F04LogH2 = N3.frac (60392019390278892078749244534102900348747659422489214366592908565307855712) (297231529980797142614029821755299839925599334877426210890638108802027766185) := rfl
  have hInt19 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (297231529980797142614029821755299839925599334877426210890638108802027766185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272671403038278712645632107721086219951335240730981481115911802239727437243627556068370216928066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20083732381285183689849 : Int) * (60392019390278892078749244534102900348747659422489214366592908565307855712 : Int) * (272671403038278712645632107721086219951335240730981481115911802239727437243627556068370216928066785 : Int) = (1212897155399746880389932694073047045957216220377915000637900248963515742019901781356574251067488 : Int) * 917370384817165410800761 * 297231529980797142614029821755299839925599334877426210890638108802027766185 := rfl
  have hBridge23 : ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH2) = N3.frac (1212897155399746880389932694073047045957216220377915000637900248963515742019901781356574251067488) (272671403038278712645632107721086219951335240730981481115911802239727437243627556068370216928066785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272671403038278712645632107721086219951335240730981481115911802239727437243627556068370216928066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272671403038278712645632107721086219951335240730981481115911802239727437243627556068370216928066785 + (1212897155399746880389932694073047045957216220377915000637900248963515742019901781356574251067488 : Int) * 3) * (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 : Int) = (276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249 : Int) * 3 * 272671403038278712645632107721086219951335240730981481115911802239727437243627556068370216928066785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH2)) = N3.frac (276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249) (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249 : Int) * 818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 = (276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249 : Int) * 818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH2)) = q11EdgeS002G025082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 1 4 q11EdgeS002G025082F04LogH2 q11EdgeS002G025082F04LogH1 q11EdgeS002G025082F04LogH2_exact hBridge32
theorem q11EdgeS002G025082F04LogH0_exact : hsum (q11EdgeS002G025082F04LogY ^ 2) 0 6 = q11EdgeS002G025082F04LogH0 := by
  have hBridge1 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt2 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge6 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge8 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F04LogH0 = N3.frac (251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852) (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F04LogH1 = N3.frac (276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249) (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355) := rfl
  have hInt19 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20083732381285183689849 : Int) * (276310094504477953286801905803305361089206889392115226117825502986617984469687261412439939681269249 : Int) * (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) = (1849779330758517717406687245162052440729304594462871101077168004143736092314950417150893534498355164249751742140492384467 : Int) * 917370384817165410800761 * 818014209114836137936896323163258659854005722192944443347735406719182311730882668205110650784200355 := rfl
  have hBridge23 : ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH1) = N3.frac (1849779330758517717406687245162052440729304594462871101077168004143736092314950417150893534498355164249751742140492384467) (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 + (1849779330758517717406687245162052440729304594462871101077168004143736092314950417150893534498355164249751742140492384467 : Int) * 1) * (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) = (251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852 : Int) * 1 * 250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH1)) = N3.frac (251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852) (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852 : Int) * 250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 = (251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852 : Int) * 250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F04LogY ^ 2) * q11EdgeS002G025082F04LogH1)) = q11EdgeS002G025082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 0 5 q11EdgeS002G025082F04LogH1 q11EdgeS002G025082F04LogH0 q11EdgeS002G025082F04LogH1_exact hBridge32
theorem q11EdgeS002G025082F04LogP0_exact : (q11EdgeS002G025082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F04LogP0 := by
  have hBridge1 : q11EdgeS002G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082F04LogP1_exact : (q11EdgeS002G025082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F04LogP1 := by
  have hBridge1 : q11EdgeS002G025082F04LogP1 = N3.frac (20083732381285183689849) (917370384817165410800761) := rfl
  have hBridge2 : q11EdgeS002G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt4 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge8 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge10 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20083732381285183689849 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 1 * 917370384817165410800761 := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogP0 * (q11EdgeS002G025082F04LogY ^ 2)) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20083732381285183689849 : Int) * 917370384817165410800761 = (20083732381285183689849 : Int) * 917370384817165410800761 := rfl
  have hBridge19 : (q11EdgeS002G025082F04LogP0 * (q11EdgeS002G025082F04LogY ^ 2)) = q11EdgeS002G025082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 0 q11EdgeS002G025082F04LogP0 q11EdgeS002G025082F04LogP1 q11EdgeS002G025082F04LogP0_exact hBridge19
theorem q11EdgeS002G025082F04LogP2_exact : (q11EdgeS002G025082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F04LogP2 := by
  have hBridge1 : q11EdgeS002G025082F04LogP2 = N3.frac (403356306363083034973788174337893890625642801) (841568422939594150063383040733624482395238179121) := rfl
  have hBridge2 : q11EdgeS002G025082F04LogP1 = N3.frac (20083732381285183689849) (917370384817165410800761) := rfl
  have hBridge3 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt4 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge8 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge10 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge9.trans hBridge8
  have hInt11 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841568422939594150063383040733624482395238179121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20083732381285183689849 : Int) * (20083732381285183689849 : Int) * (841568422939594150063383040733624482395238179121 : Int) = (403356306363083034973788174337893890625642801 : Int) * 917370384817165410800761 * 917370384817165410800761 := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogP1 * (q11EdgeS002G025082F04LogY ^ 2)) = N3.frac (403356306363083034973788174337893890625642801) (841568422939594150063383040733624482395238179121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841568422939594150063383040733624482395238179121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841568422939594150063383040733624482395238179121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (403356306363083034973788174337893890625642801 : Int) * 841568422939594150063383040733624482395238179121 = (403356306363083034973788174337893890625642801 : Int) * 841568422939594150063383040733624482395238179121 := rfl
  have hBridge19 : (q11EdgeS002G025082F04LogP1 * (q11EdgeS002G025082F04LogY ^ 2)) = q11EdgeS002G025082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 1 q11EdgeS002G025082F04LogP1 q11EdgeS002G025082F04LogP2 q11EdgeS002G025082F04LogP1_exact hBridge19
theorem q11EdgeS002G025082F04LogP3_exact : (q11EdgeS002G025082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F04LogP3 := by
  have hBridge1 : q11EdgeS002G025082F04LogP3 = N3.frac (8100900111299837732267312740614231193055296543615294426126643627049) (772029948002070500296181355208571012793764506175133015300358724161111081) := rfl
  have hBridge2 : q11EdgeS002G025082F04LogP2 = N3.frac (403356306363083034973788174337893890625642801) (841568422939594150063383040733624482395238179121) := rfl
  have hBridge3 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt4 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge8 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge10 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge9.trans hBridge8
  have hInt11 : (841568422939594150063383040733624482395238179121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (772029948002070500296181355208571012793764506175133015300358724161111081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (403356306363083034973788174337893890625642801 : Int) * (20083732381285183689849 : Int) * (772029948002070500296181355208571012793764506175133015300358724161111081 : Int) = (8100900111299837732267312740614231193055296543615294426126643627049 : Int) * 841568422939594150063383040733624482395238179121 * 917370384817165410800761 := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogP2 * (q11EdgeS002G025082F04LogY ^ 2)) = N3.frac (8100900111299837732267312740614231193055296543615294426126643627049) (772029948002070500296181355208571012793764506175133015300358724161111081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (772029948002070500296181355208571012793764506175133015300358724161111081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (772029948002070500296181355208571012793764506175133015300358724161111081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8100900111299837732267312740614231193055296543615294426126643627049 : Int) * 772029948002070500296181355208571012793764506175133015300358724161111081 = (8100900111299837732267312740614231193055296543615294426126643627049 : Int) * 772029948002070500296181355208571012793764506175133015300358724161111081 := rfl
  have hBridge19 : (q11EdgeS002G025082F04LogP2 * (q11EdgeS002G025082F04LogY ^ 2)) = q11EdgeS002G025082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 2 q11EdgeS002G025082F04LogP2 q11EdgeS002G025082F04LogP3 q11EdgeS002G025082F04LogP2_exact hBridge19
theorem q11EdgeS002G025082F04LogP4_exact : (q11EdgeS002G025082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F04LogP4 := by
  have hBridge1 : q11EdgeS002G025082F04LogP4 = N3.frac (162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601) (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641) := rfl
  have hBridge2 : q11EdgeS002G025082F04LogP3 = N3.frac (8100900111299837732267312740614231193055296543615294426126643627049) (772029948002070500296181355208571012793764506175133015300358724161111081) := rfl
  have hBridge3 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt4 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge8 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge10 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge9.trans hBridge8
  have hInt11 : (772029948002070500296181355208571012793764506175133015300358724161111081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8100900111299837732267312740614231193055296543615294426126643627049 : Int) * (20083732381285183689849 : Int) * (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 : Int) = (162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601 : Int) * 772029948002070500296181355208571012793764506175133015300358724161111081 * 917370384817165410800761 := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogP3 * (q11EdgeS002G025082F04LogY ^ 2)) = N3.frac (162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601) (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601 : Int) * 708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 = (162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601 : Int) * 708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 := rfl
  have hBridge19 : (q11EdgeS002G025082F04LogP3 * (q11EdgeS002G025082F04LogY ^ 2)) = q11EdgeS002G025082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 3 q11EdgeS002G025082F04LogP3 q11EdgeS002G025082F04LogP4 q11EdgeS002G025082F04LogP3_exact hBridge19
theorem q11EdgeS002G025082F04LogP5_exact : (q11EdgeS002G025082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F04LogP5 := by
  have hBridge1 : q11EdgeS002G025082F04LogP5 = N3.frac (3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249) (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801) := rfl
  have hBridge2 : q11EdgeS002G025082F04LogP4 = N3.frac (162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601) (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641) := rfl
  have hBridge3 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt4 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge8 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge10 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge9.trans hBridge8
  have hInt11 : (708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162696309882869299648421299940610837657564936610879730405049590846204607952200694443125601 : Int) * (20083732381285183689849 : Int) * (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 : Int) = (3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249 : Int) * 708237410489035617261382097976847324548922703197354496404965720103188148684746898878883680332641 * 917370384817165410800761 := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogP4 * (q11EdgeS002G025082F04LogY ^ 2)) = N3.frac (3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249) (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249 : Int) * 649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 = (3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249 : Int) * 649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 := rfl
  have hBridge19 : (q11EdgeS002G025082F04LogP4 * (q11EdgeS002G025082F04LogY ^ 2)) = q11EdgeS002G025082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 4 q11EdgeS002G025082F04LogP4 q11EdgeS002G025082F04LogP5 q11EdgeS002G025082F04LogP4_exact hBridge19
theorem q11EdgeS002G025082F04LogP6_exact : (q11EdgeS002G025082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F04LogP6 := by
  have hBridge1 : q11EdgeS002G025082F04LogP6 = N3.frac (65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401) (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561) := rfl
  have hBridge2 : q11EdgeS002G025082F04LogP5 = N3.frac (3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249) (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801) := rfl
  have hBridge3 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hInt4 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge8 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge10 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge9.trans hBridge8
  have hInt11 : (649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3267549147110190804517003769016498481927519670268280726983459183823595073340371551571123437514856730165735724249 : Int) * (20083732381285183689849 : Int) * (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 : Int) = (65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401 : Int) * 649716025802239346483491111336357082404570051648936848420844412863022354182979098389991896815626256378629293894655939801 * 917370384817165410800761 := rfl
  have hBridge15 : (q11EdgeS002G025082F04LogP5 * (q11EdgeS002G025082F04LogY ^ 2)) = N3.frac (65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401) (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401 : Int) * 596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 = (65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401 : Int) * 596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 := rfl
  have hBridge19 : (q11EdgeS002G025082F04LogP5 * (q11EdgeS002G025082F04LogY ^ 2)) = q11EdgeS002G025082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04LogY ^ 2) 5 q11EdgeS002G025082F04LogP5 q11EdgeS002G025082F04LogP6 q11EdgeS002G025082F04LogP5_exact hBridge19
def q11EdgeS002G025082F04LogPositive : QI := ⟨((2122481287039 : Rat) / 549755813888), ((2122481287077 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082F04LogPositive_exact : logPos q11EdgeS002G025082F04LogArgument q11EdgeS002G025082F04LogK = q11EdgeS002G025082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082F04LogArgument q11EdgeS002G025082F04LogK q11EdgeS002G025082F04LogDown q11EdgeS002G025082F04LogUp q11EdgeS002G025082F04LogY q11EdgeS002G025082F04LogH0 q11EdgeS002G025082F04LogP6 q11EdgeS002G025082F04LogPositive
    q11EdgeS002G025082F04LogDown_exact q11EdgeS002G025082F04LogUp_exact q11EdgeS002G025082F04LogY_exact q11EdgeS002G025082F04LogH0_exact q11EdgeS002G025082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F04LogDown = N3.frac (408038728181) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082F04LogUp = N3.frac (816077456363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082F04LogY = N3.frac (-141717085707) (957794542069) := rfl
  have hBridge7 : q11EdgeS002G025082F04LogH0 = N3.frac (251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852) (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385) := rfl
  have hBridge8 : q11EdgeS002G025082F04LogP6 = N3.frac (65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401) (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408038728181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408038728180 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957794542069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957794542068 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141717085707 : Int) * 1 < (0 : Int) * 957794542069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141717085706 rfl
  have hBridge16 : q11EdgeS002G025082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082F04LogY) = N3.frac (141717085707) (957794542069) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141717085707) (957794542069))
  have hInt18 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141717085707 : Int) * (251990449264620666113550765109659529166488774479303557743102266956407342452761903297297773808514463870022029891583029207852 : Int) * (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 : Int) = (-35711352095779682062457504373141044748476555925136856590349247454327173383182158248447594512321544082617066918123588068155846201371364 : Int) * 957794542069 * 250140669933862148396144077864497476725759469884840686642025098952263606360446952880146880274016108705772278149442536823385 := rfl
  have hBridge22 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0) = N3.frac (-35711352095779682062457504373141044748476555925136856590349247454327173383182158248447594512321544082617066918123588068155846201371364) (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35711352095779682062457504373141044748476555925136856590349247454327173383182158248447594512321544082617066918123588068155846201371364 : Int) * (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 : Int) = (-71422704191559364124915008746282089496953111850273713180698494908654346766364316496895189024643088165234133836247176136311692402742728 : Int) * 1 * 239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) = N3.frac (-71422704191559364124915008746282089496953111850273713180698494908654346766364316496895189024643088165234133836247176136311692402742728) (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (570874511366322743827413372834500961116975382611066423220425963941673917624424246379617417892853673808722034773907941178709735150340496591732468691282272709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141717085707 : Int) * (65624582613257723358302426789918284075835035235615509695059555779016282835510788780183848135538840455274097694853383666020126204448401 : Int) * (570874511366322743827413372834500961116975382611066423220425963941673917624424246379617417892853673808722034773907941178709735150340496591732468691282272709 : Int) = (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507 : Int) * 957794542069 * 596030240612079680471994039491961703402596780590431935620370407564786853319168270537706621453844030078432830220174793910568843448798068420988561 := rfl
  have hBridge32 : ((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) = N3.frac (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507) (570874511366322743827413372834500961116975382611066423220425963941673917624424246379617417892853673808722034773907941178709735150340496591732468691282272709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957794542069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141717085707 : Int) * (-141717085707 : Int) * (917370384817165410800761 : Int) = (20083732381285183689849 : Int) * 957794542069 * 957794542069 := rfl
  have hBridge37 : (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) = N3.frac (20083732381285183689849) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082F04LogY ^ 2) = (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogY) := pow_two q11EdgeS002G025082F04LogY
  have hBridge39 : (q11EdgeS002G025082F04LogY ^ 2) = N3.frac (20083732381285183689849) (917370384817165410800761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 917370384817165410800761 - (20083732381285183689849 : Int) * 1) * (917370384817165410800761 : Int) = (897286652435880227110912 : Int) * 1 * 917370384817165410800761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2)) = N3.frac (897286652435880227110912) (917370384817165410800761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (570874511366322743827413372834500961116975382611066423220425963941673917624424246379617417892853673808722034773907941178709735150340496591732468691282272709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (917370384817165410800761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (558376515900878065656955415227617140362176469303309197522832461108042161727901148565309159550476239517831950393684262621660963743084827124710714694673891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (897286652435880227110912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507 : Int) * 917370384817165410800761 * (558376515900878065656955415227617140362176469303309197522832461108042161727901148565309159550476239517831950393684262621660963743084827124710714694673891328 : Int) = (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507 : Int) * 570874511366322743827413372834500961116975382611066423220425963941673917624424246379617417892853673808722034773907941178709735150340496591732468691282272709 * (897286652435880227110912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))) = N3.frac (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507) (558376515900878065656955415227617140362176469303309197522832461108042161727901148565309159550476239517831950393684262621660963743084827124710714694673891328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (558376515900878065656955415227617140362176469303309197522832461108042161727901148565309159550476239517831950393684262621660963743084827124710714694673891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507 : Int) * (279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 : Int) = (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507 : Int) * 1 * 558376515900878065656955415227617140362176469303309197522832461108042161727901148565309159550476239517831950393684262621660963743084827124710714694673891328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2)))) = N3.frac (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507) (279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G025082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G025082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G025082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((816077456363 : Int) * 549755813888 - (408038728181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G025082F04LogUp - q11EdgeS002G025082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816077456362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408038728181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (816077456362 : Int) = (1 : Int) * 1099511627776 * (408038728181 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082F04LogUp - q11EdgeS002G025082F04LogDown) / q11EdgeS002G025082F04LogDown) = N3.frac (1) (816077456362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71422704191559364124915008746282089496953111850273713180698494908654346766364316496895189024643088165234133836247176136311692402742728 : Int) * 279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 - (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507 : Int) * 239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565) * (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 : Int) = (-4577617082794536354269780222613511541246598826216546261931277216442200925464109171166583356356694070940463065626413221110186140030314348558147680776989851309 : Int) * 239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 * 279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) = N3.frac (-4577617082794536354269780222613511541246598826216546261931277216442200925464109171166583356356694070940463065626413221110186140030314348558147680776989851309) (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4577617082794536354269780222613511541246598826216546261931277216442200925464109171166583356356694070940463065626413221110186140030314348558147680776989851309 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520) * (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 : Int) = (5653715675893403570789426648888157349726898076237378284648872852153871084954044205061445094588192107984974895399167696064867626148861773758016875869619156969396200872305379 : Int) * 15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) + ((q11EdgeS002G025082F04LogK : Rat) * L2.lo)) = N3.frac (5653715675893403570789426648888157349726898076237378284648872852153871084954044205061445094588192107984974895399167696064867626148861773758016875869619156969396200872305379) (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2193622026753449543652324845537067337137121843691571847411127525781594206788183083649428841091156655248625519403759603156525214704976106561363522014790287360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71422704191559364124915008746282089496953111850273713180698494908654346766364316496895189024643088165234133836247176136311692402742728 : Int) * 279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 + (9300124598689146815648240887412942347901486976079088126353244500804197706748635436684488389441230005427478203198628105796328088902770649176104507 : Int) * 239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565) * (2193622026753449543652324845537067337137121843691571847411127525781594206788183083649428841091156655248625519403759603156525214704976106561363522014790287360 : Int) = (-653945297395931806916282010413172149090167881135340384937511074649049147196521060489176208331628621157418252147055802679762435484674036968406129909659765077 : Int) * 239583368412136372939657339863572640153354776954591181627317954981787732544978764988006701833510228077374483407140209304383706005483565 * 279188257950439032828477707613808570181088234651654598761416230554021080863950574282654579775238119758915975196842131310830481871542413562355357347336945664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) = N3.frac (-653945297395931806916282010413172149090167881135340384937511074649049147196521060489176208331628621157418252147055802679762435484674036968406129909659765077) (2193622026753449543652324845537067337137121843691571847411127525781594206788183083649428841091156655248625519403759603156525214704976106561363522014790287360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2193622026753449543652324845537067337137121843691571847411127525781594206788183083649428841091156655248625519403759603156525214704976106561363522014790287360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816077456362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-653945297395931806916282010413172149090167881135340384937511074649049147196521060489176208331628621157418252147055802679762435484674036968406129909659765077 : Int) * 816077456362 + (1 : Int) * 2193622026753449543652324845537067337137121843691571847411127525781594206788183083649428841091156655248625519403759603156525214704976106561363522014790287360) * (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 : Int) = (-4577617081752706598457482275474735097918527824565823193914251239532796342570566214978159334533734819112602056842440687534957631673195096690087147843677962579 : Int) * 2193622026753449543652324845537067337137121843691571847411127525781594206788183083649428841091156655248625519403759603156525214704976106561363522014790287360 * 816077456362 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) + ((q11EdgeS002G025082F04LogUp - q11EdgeS002G025082F04LogDown) / q11EdgeS002G025082F04LogDown)) = N3.frac (-4577617081752706598457482275474735097918527824565823193914251239532796342570566214978159334533734819112602056842440687534957631673195096690087147843677962579) (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4577617081752706598457482275474735097918527824565823193914251239532796342570566214978159334533734819112602056842440687534957631673195096690087147843677962579 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520) * (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 : Int) = (5653715675992760198816811413775244344294909230904591714688925751928846918893101585000643681863512441593710649422700669649583543752552603531026614024118295344256703871098141 : Int) * 15355354187274146805566273918759471359959852905841002931877892680471159447517281585546001887638096586740378635826317222095676502934832745929544654103532011520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) + ((q11EdgeS002G025082F04LogUp - q11EdgeS002G025082F04LogDown) / q11EdgeS002G025082F04LogDown)) + ((q11EdgeS002G025082F04LogK : Rat) * L2.hi)) = N3.frac (5653715675992760198816811413775244344294909230904591714688925751928846918893101585000643681863512441593710649422700669649583543752552603531026614024118295344256703871098141) (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244962574078 : Int) * 1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 ≤ (5653715675893403570789426648888157349726898076237378284648872852153871084954044205061445094588192107984974895399167696064867626148861773758016875869619156969396200872305379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1214847747265990595756163039790839970150146168743754663217149551379558375621778941093839802993452167353056564329871964459008591639858875898345876191015836978758382050607104 rfl
  have hInt115 : (5653715675893403570789426648888157349726898076237378284648872852153871084954044205061445094588192107984974895399167696064867626148861773758016875869619156969396200872305379 : Int) * 1099511627776 < ((4244962574078 : Int)+1) * 1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249552943506461454030049301399447749572587605998467448663905582484954968906160052889047645092151221122397636016723534779546983057142843188257732331736163021241617949392895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) + ((q11EdgeS002G025082F04LogK : Rat) * L2.lo))) = N3.frac (4244962574078) 1099511627776 := root129_rdn_cert (4244962574078 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244962574154 : Int)-1) * 1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 < (5653715675992760198816811413775244344294909230904591714688925751928846918893101585000643681863512441593710649422700669649583543752552603531026614024118295344256703871098141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628563752056453607054307690912875598018251104423956980870677796937103336040280996384341874545607231559472734875817920538937998530791733355957049516954766111517491557564415 rfl
  have hInt119 : (5653715675992760198816811413775244344294909230904591714688925751928846918893101585000643681863512441593710649422700669649583543752552603531026614024118295344256703871098141 : Int) * 1099511627776 ≤ (4244962574154 : Int) * 1464400690772452049786212341190287719722733774742222111881055133864513344527938993982887448085603388475454200346595499238555574697001719086603608522752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 835836938715998442731904650277412121704482670318265131010377336927410008487657997598545573539996156915981465470777578699617576166209985730646559005797233888482508442435584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) + ((q11EdgeS002G025082F04LogUp - q11EdgeS002G025082F04LogDown) / q11EdgeS002G025082F04LogDown)) + ((q11EdgeS002G025082F04LogK : Rat) * L2.hi))) = N3.frac (4244962574154) 1099511627776 := root129_rup_cert (4244962574154 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082F04LogPositive.lo = N3.frac (2122481287039) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G025082F04LogPositive.hi = N3.frac (2122481287077) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244962574078 : Int) * 549755813888 = (2122481287039 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) + ((q11EdgeS002G025082F04LogK : Rat) * L2.lo))) = q11EdgeS002G025082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244962574154 : Int) * 549755813888 = (2122481287077 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082F04LogY * q11EdgeS002G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F04LogY) * q11EdgeS002G025082F04LogP6) / ((1 : Rat) - (q11EdgeS002G025082F04LogY ^ 2))))) + ((q11EdgeS002G025082F04LogUp - q11EdgeS002G025082F04LogDown) / q11EdgeS002G025082F04LogDown)) + ((q11EdgeS002G025082F04LogK : Rat) * L2.hi))) = q11EdgeS002G025082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082F04LogValue : QI := ⟨((2122481287039 : Rat) / 549755813888), ((2122481287077 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082F04LogValue_exact : logI q11EdgeS002G025082F04LogArgument = q11EdgeS002G025082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082F04LogArgument q11EdgeS002G025082F04LogK q11EdgeS002G025082F04LogPositive q11EdgeS002G025082F04LogValue q11EdgeS002G025082F04LogK_exact q11EdgeS002G025082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F04LogArgument = N3.frac (1203219777164529337414677314062143705502029001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (1203219777164529337414677314062143705502029001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203219777164529337414677314062143705502029000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F04LogPositive.lo = N3.frac (2122481287039) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G025082F04LogPositive.hi = N3.frac (2122481287077) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082F04LogValue.lo = N3.frac (2122481287039) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G025082F04LogValue.hi = N3.frac (2122481287077) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2122481287039 : Int) * 549755813888 = (2122481287039 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G025082F04LogPositive.lo = q11EdgeS002G025082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2122481287077 : Int) * 549755813888 = (2122481287077 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082F04LogPositive.hi = q11EdgeS002G025082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082F04AtanMagnitude : Rat := ((34675028539729645889501 : Rat) / 928532677650000000000)
def q11EdgeS002G025082F04AtanReduced : Rat := ((928532677650000000000 : Rat) / 34675028539729645889501)
def q11EdgeS002G025082F04AtanRatio : Rat := ((928532677650000000000 : Rat) / 34675028539729645889501)
def q11EdgeS002G025082F04AtanDown : Rat := ((29442873411 : Rat) / 1099511627776)
def q11EdgeS002G025082F04AtanUp : Rat := ((7360718353 : Rat) / 274877906944)
def q11EdgeS002G025082F04AtanIndex : Nat := 0
theorem q11EdgeS002G025082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082F04AtanArgument = q11EdgeS002G025082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082F04AtanArgument = N3.frac (34675028539729645889501) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (34675028539729645889501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34675028539729645889501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082F04AtanMagnitude = N3.frac (34675028539729645889501) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34675028539729645889501 : Int) * 928532677650000000000 = (34675028539729645889501 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082F04AtanArgument = q11EdgeS002G025082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082F04AtanMagnitude = q11EdgeS002G025082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G025082F04AtanMagnitude = N3.frac (34675028539729645889501) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (34675028539729645889501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33746495862079645889500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (34675028539729645889501 : Int) = (928532677650000000000 : Int) * 1 * (34675028539729645889501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082F04AtanMagnitude) = N3.frac (928532677650000000000) (34675028539729645889501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082F04AtanReduced = N3.frac (928532677650000000000) (34675028539729645889501) := rfl
  have hInt14 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 34675028539729645889501 = (928532677650000000000 : Int) * 34675028539729645889501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082F04AtanMagnitude) = q11EdgeS002G025082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082F04AtanIndex_exact : atIdx q11EdgeS002G025082F04AtanReduced = q11EdgeS002G025082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G025082F04AtanReduced = N3.frac (928532677650000000000) (34675028539729645889501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34675028539729645889501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34675028539729645889500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (928532677650000000000 : Int) * 8 < (1 : Int) * 34675028539729645889501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27246767118529645889500 rfl
  have hBridge13 : q11EdgeS002G025082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082F04AtanIndex]
theorem q11EdgeS002G025082F04AtanRatio_exact : (q11EdgeS002G025082F04AtanReduced - (q11EdgeS002G025082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082F04AtanReduced * ((q11EdgeS002G025082F04AtanIndex : Rat) / 4)) = q11EdgeS002G025082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G025082F04AtanReduced = N3.frac (928532677650000000000) (34675028539729645889501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 1 - (0 : Int) * 34675028539729645889501) * (34675028539729645889501 : Int) = (928532677650000000000 : Int) * 34675028539729645889501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082F04AtanReduced - ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (928532677650000000000) (34675028539729645889501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34675028539729645889501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082F04AtanReduced * ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082F04AtanReduced * ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (928532677650000000000 : Int) * 1 * (34675028539729645889501 : Int) = (928532677650000000000 : Int) * 34675028539729645889501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F04AtanReduced - ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F04AtanReduced * ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (928532677650000000000) (34675028539729645889501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082F04AtanRatio = N3.frac (928532677650000000000) (34675028539729645889501) := rfl
  have hInt35 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34675028539729645889501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (928532677650000000000 : Int) * 34675028539729645889501 = (928532677650000000000 : Int) * 34675028539729645889501 := rfl
  have hBridge38 : ((q11EdgeS002G025082F04AtanReduced - ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F04AtanReduced * ((q11EdgeS002G025082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082F04AtanDown_exact : rdn q11EdgeS002G025082F04AtanRatio = q11EdgeS002G025082F04AtanDown := by
  have hBridge1 : q11EdgeS002G025082F04AtanRatio = N3.frac (928532677650000000000) (34675028539729645889501) := rfl
  have hInt2 : 0 < (34675028539729645889501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29442873411 : Int) * 34675028539729645889501 ≤ (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28087246317965563042089 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 < ((29442873411 : Int)+1) * 34675028539729645889501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6587782221764082847411 rfl
  have hBridge5 : (rdn q11EdgeS002G025082F04AtanRatio) = N3.frac (29442873411) 1099511627776 := root129_rdn_cert (29442873411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29442873411 : Int) * 1099511627776 = (29442873411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082F04AtanRatio) = q11EdgeS002G025082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082F04AtanUp_exact : rup q11EdgeS002G025082F04AtanRatio = q11EdgeS002G025082F04AtanUp := by
  have hBridge1 : q11EdgeS002G025082F04AtanRatio = N3.frac (928532677650000000000) (34675028539729645889501) := rfl
  have hInt2 : 0 < (34675028539729645889501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29442873412 : Int)-1) * 34675028539729645889501 < (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28087246317965563042088 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 ≤ (29442873412 : Int) * 34675028539729645889501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6587782221764082847412 rfl
  have hBridge5 : (rup q11EdgeS002G025082F04AtanRatio) = N3.frac (29442873412) 1099511627776 := root129_rup_cert (29442873412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F04AtanUp = N3.frac (7360718353) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29442873412 : Int) * 274877906944 = (7360718353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082F04AtanRatio) = q11EdgeS002G025082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082F04AtanH0 : Rat := ((141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G025082F04AtanH1 : Rat := ((117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G025082F04AtanH2 : Rat := ((19425368649147426976769643648473992528358952889503412655768838257404851011 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G025082F04AtanH3 : Rat := ((16067557074543971679760587162337424387915071962935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G025082F04AtanH4 : Rat := ((13290382070608655384793647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F04AtanP1 : Rat := ((866882794696170774921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082F04AtanP2 : Rat := ((751485779740243369413976966402105642556241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082F04AtanP3 : Rat := ((651450092915653203941439643860361881250918166681838932294831961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082F04AtanP4 : Rat := ((564730877151801571775254754130843941840510546184451323627373214865179453132848050081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082F04AtanP5 : Rat := ((489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082F04AtanP6 : Rat := ((424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082F04AtanH6_exact : hsum (-q11EdgeS002G025082F04AtanDown ^ 2) 6 0 = q11EdgeS002G025082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge8 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (-866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082F04AtanH5_exact : hsum (-q11EdgeS002G025082F04AtanDown ^ 2) 5 1 = q11EdgeS002G025082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge8 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (-866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-866882794696170774921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH6)) = q11EdgeS002G025082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F04AtanDown ^ 2) 5 0 q11EdgeS002G025082F04AtanH6 q11EdgeS002G025082F04AtanH5 q11EdgeS002G025082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e734467b42efdc3e : q11EdgeS002G025082F04AtanH4 = N3.frac (13290382070608655384793647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanH4_exact : hsum (-q11EdgeS002G025082F04AtanDown ^ 2) 4 2 = q11EdgeS002G025082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge8 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (-866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F04AtanH4 = N3.frac (13290382070608655384793647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e734467b42efdc3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-866882794696170774921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-866882794696170774921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH5) = N3.frac (-866882794696170774921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-866882794696170774921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290382070608655384793647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH5)) = N3.frac (13290382070608655384793647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290382070608655384793647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290382070608655384793647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH5)) = q11EdgeS002G025082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F04AtanDown ^ 2) 4 1 q11EdgeS002G025082F04AtanH5 q11EdgeS002G025082F04AtanH4 q11EdgeS002G025082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4dc7607fdec7fd21 : q11EdgeS002G025082F04AtanH3 = N3.frac (16067557074543971679760587162337424387915071962935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanH3_exact : hsum (-q11EdgeS002G025082F04AtanDown ^ 2) 3 3 = q11EdgeS002G025082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge8 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (-866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F04AtanH3 = N3.frac (16067557074543971679760587162337424387915071962935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dc7607fdec7fd21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F04AtanH4 = N3.frac (13290382070608655384793647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e734467b42efdc3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-866882794696170774921 : Int) * (13290382070608655384793647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1280133727994345782849428220241261185740858543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH4) = N3.frac (-1280133727994345782849428220241261185740858543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1280133727994345782849428220241261185740858543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067557074543971679760587162337424387915071962935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH4)) = N3.frac (16067557074543971679760587162337424387915071962935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067557074543971679760587162337424387915071962935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067557074543971679760587162337424387915071962935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH4)) = q11EdgeS002G025082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F04AtanDown ^ 2) 3 2 q11EdgeS002G025082F04AtanH4 q11EdgeS002G025082F04AtanH3 q11EdgeS002G025082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69d7170d1ecfec4c : q11EdgeS002G025082F04AtanH2 = N3.frac (19425368649147426976769643648473992528358952889503412655768838257404851011) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanH2_exact : hsum (-q11EdgeS002G025082F04AtanDown ^ 2) 2 4 = q11EdgeS002G025082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge8 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (-866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F04AtanH2 = N3.frac (19425368649147426976769643648473992528358952889503412655768838257404851011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69d7170d1ecfec4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F04AtanH3 = N3.frac (16067557074543971679760587162337424387915071962935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dc7607fdec7fd21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-866882794696170774921 : Int) * (16067557074543971679760587162337424387915071962935 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1989812682960129729325771939622229148673995225679176713765991362793305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH3) = N3.frac (-1989812682960129729325771939622229148673995225679176713765991362793305) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1989812682960129729325771939622229148673995225679176713765991362793305 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19425368649147426976769643648473992528358952889503412655768838257404851011 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH3)) = N3.frac (19425368649147426976769643648473992528358952889503412655768838257404851011) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19425368649147426976769643648473992528358952889503412655768838257404851011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19425368649147426976769643648473992528358952889503412655768838257404851011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH3)) = q11EdgeS002G025082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F04AtanDown ^ 2) 2 3 q11EdgeS002G025082F04AtanH3 q11EdgeS002G025082F04AtanH2 q11EdgeS002G025082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b67dbf8d7bf356ad : q11EdgeS002G025082F04AtanH1 = N3.frac (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanH1_exact : hsum (-q11EdgeS002G025082F04AtanDown ^ 2) 1 5 = q11EdgeS002G025082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge8 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (-866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F04AtanH1 = N3.frac (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b67dbf8d7bf356ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F04AtanH2 = N3.frac (19425368649147426976769643648473992528358952889503412655768838257404851011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69d7170d1ecfec4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-866882794696170774921 : Int) * (19425368649147426976769643648473992528358952889503412655768838257404851011 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-16839517862576301161136104984764471563386098413349507937101573602153839184270851128752420295131 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH2) = N3.frac (-16839517862576301161136104984764471563386098413349507937101573602153839184270851128752420295131) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-16839517862576301161136104984764471563386098413349507937101573602153839184270851128752420295131 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH2)) = N3.frac (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH2)) = q11EdgeS002G025082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F04AtanDown ^ 2) 1 4 q11EdgeS002G025082F04AtanH2 q11EdgeS002G025082F04AtanH1 q11EdgeS002G025082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c79be3d018339c21 : q11EdgeS002G025082F04AtanH0 = N3.frac (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanH0_exact : hsum (-q11EdgeS002G025082F04AtanDown ^ 2) 0 6 = q11EdgeS002G025082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge8 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (-866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F04AtanH0 = N3.frac (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c79be3d018339c21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F04AtanH1 = N3.frac (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b67dbf8d7bf356ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-866882794696170774921 : Int) * (117428768422062325628242785524371072888458590434375853823275983709415623400382417697876657520626287 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-33932326315815612264384898283760922973451214790989268169458621048079253962135912516372964505111975275605867587344316109 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH1) = N3.frac (-33932326315815612264384898283760922973451214790989268169458621048079253962135912516372964505111975275605867587344316109) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-33932326315815612264384898283760922973451214790989268169458621048079253962135912516372964505111975275605867587344316109 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH1)) = N3.frac (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F04AtanDown ^ 2)) * q11EdgeS002G025082F04AtanH1)) = q11EdgeS002G025082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F04AtanDown ^ 2) 0 5 q11EdgeS002G025082F04AtanH1 q11EdgeS002G025082F04AtanH0 q11EdgeS002G025082F04AtanH1_exact hBridge33
theorem q11EdgeS002G025082F04AtanP0_exact : (q11EdgeS002G025082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e04c51fec14f1402 : q11EdgeS002G025082F04AtanP1 = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanP1_exact : (q11EdgeS002G025082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G025082F04AtanP1 = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e04c51fec14f1402
  have hBridge2 : q11EdgeS002G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge10 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (866882794696170774921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04AtanP0 * (q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (866882794696170774921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (866882794696170774921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F04AtanP0 * (q11EdgeS002G025082F04AtanDown ^ 2)) = q11EdgeS002G025082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04AtanDown ^ 2) 0 q11EdgeS002G025082F04AtanP0 q11EdgeS002G025082F04AtanP1 q11EdgeS002G025082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_81d95e74fcff5dd4 : q11EdgeS002G025082F04AtanP2 = N3.frac (751485779740243369413976966402105642556241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanP2_exact : (q11EdgeS002G025082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G025082F04AtanP2 = N3.frac (751485779740243369413976966402105642556241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81d95e74fcff5dd4
  have hBridge2 : q11EdgeS002G025082F04AtanP1 = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e04c51fec14f1402
  have hBridge3 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge10 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (866882794696170774921 : Int) * (866882794696170774921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (751485779740243369413976966402105642556241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04AtanP1 * (q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (751485779740243369413976966402105642556241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (751485779740243369413976966402105642556241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (751485779740243369413976966402105642556241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F04AtanP1 * (q11EdgeS002G025082F04AtanDown ^ 2)) = q11EdgeS002G025082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04AtanDown ^ 2) 1 q11EdgeS002G025082F04AtanP1 q11EdgeS002G025082F04AtanP2 q11EdgeS002G025082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f83c2b967f1a110 : q11EdgeS002G025082F04AtanP3 = N3.frac (651450092915653203941439643860361881250918166681838932294831961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanP3_exact : (q11EdgeS002G025082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G025082F04AtanP3 = N3.frac (651450092915653203941439643860361881250918166681838932294831961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f83c2b967f1a110
  have hBridge2 : q11EdgeS002G025082F04AtanP2 = N3.frac (751485779740243369413976966402105642556241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81d95e74fcff5dd4
  have hBridge3 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge10 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (751485779740243369413976966402105642556241 : Int) * (866882794696170774921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (651450092915653203941439643860361881250918166681838932294831961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04AtanP2 * (q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (651450092915653203941439643860361881250918166681838932294831961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (651450092915653203941439643860361881250918166681838932294831961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (651450092915653203941439643860361881250918166681838932294831961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F04AtanP2 * (q11EdgeS002G025082F04AtanDown ^ 2)) = q11EdgeS002G025082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04AtanDown ^ 2) 2 q11EdgeS002G025082F04AtanP2 q11EdgeS002G025082F04AtanP3 q11EdgeS002G025082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_88c1960dd081ba9c : q11EdgeS002G025082F04AtanP4 = N3.frac (564730877151801571775254754130843941840510546184451323627373214865179453132848050081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanP4_exact : (q11EdgeS002G025082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G025082F04AtanP4 = N3.frac (564730877151801571775254754130843941840510546184451323627373214865179453132848050081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88c1960dd081ba9c
  have hBridge2 : q11EdgeS002G025082F04AtanP3 = N3.frac (651450092915653203941439643860361881250918166681838932294831961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f83c2b967f1a110
  have hBridge3 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge10 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (651450092915653203941439643860361881250918166681838932294831961 : Int) * (866882794696170774921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (564730877151801571775254754130843941840510546184451323627373214865179453132848050081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04AtanP3 * (q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (564730877151801571775254754130843941840510546184451323627373214865179453132848050081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564730877151801571775254754130843941840510546184451323627373214865179453132848050081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (564730877151801571775254754130843941840510546184451323627373214865179453132848050081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F04AtanP3 * (q11EdgeS002G025082F04AtanDown ^ 2)) = q11EdgeS002G025082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04AtanDown ^ 2) 3 q11EdgeS002G025082F04AtanP3 q11EdgeS002G025082F04AtanP4 q11EdgeS002G025082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_abcdc8d8fe1620ef : q11EdgeS002G025082F04AtanP5 = N3.frac (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanP5_exact : (q11EdgeS002G025082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G025082F04AtanP5 = N3.frac (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_abcdc8d8fe1620ef
  have hBridge2 : q11EdgeS002G025082F04AtanP4 = N3.frac (564730877151801571775254754130843941840510546184451323627373214865179453132848050081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88c1960dd081ba9c
  have hBridge3 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge10 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564730877151801571775254754130843941840510546184451323627373214865179453132848050081 : Int) * (866882794696170774921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04AtanP4 * (q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F04AtanP4 * (q11EdgeS002G025082F04AtanDown ^ 2)) = q11EdgeS002G025082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04AtanDown ^ 2) 4 q11EdgeS002G025082F04AtanP4 q11EdgeS002G025082F04AtanP5 q11EdgeS002G025082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3228f886d4bc4d7e : q11EdgeS002G025082F04AtanP6 = N3.frac (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanP6_exact : (q11EdgeS002G025082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G025082F04AtanP6 = N3.frac (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3228f886d4bc4d7e
  have hBridge2 : q11EdgeS002G025082F04AtanP5 = N3.frac (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_abcdc8d8fe1620ef
  have hBridge3 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29442873411 : Int) * (29442873411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (866882794696170774921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F04AtanDown ^ 2) = (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanDown) := pow_two q11EdgeS002G025082F04AtanDown
  have hBridge10 : (q11EdgeS002G025082F04AtanDown ^ 2) = N3.frac (866882794696170774921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (489555481036573641042710134896733941716134237481669684710597945153961665283566387258891034498633586818601 : Int) * (866882794696170774921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F04AtanP5 * (q11EdgeS002G025082F04AtanDown ^ 2)) = N3.frac (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F04AtanP5 * (q11EdgeS002G025082F04AtanDown ^ 2)) = q11EdgeS002G025082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F04AtanDown ^ 2) 5 q11EdgeS002G025082F04AtanP5 q11EdgeS002G025082F04AtanP6 q11EdgeS002G025082F04AtanP5_exact hBridge19
def q11EdgeS002G025082F04AtanSeries : QI := ⟨((65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Rat) / (715 * 2 ^ 520)), ((65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G025082F04AtanShifted : QI := ⟨((65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Rat) / (715 * 2 ^ 520)), ((65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G025082F04AtanPositive : QI := ⟨((72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239 : Rat) / (13637542724609375 * 2 ^ 520)), ((72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS002G025082F04AtanValue : QI := ⟨((424418246815 : Rat) / 274877906944), ((848836493631 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7fe9c39cb9c88dd1 : q11EdgeS002G025082F04AtanSeries.lo = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10d4547e0f2ff2c4 : q11EdgeS002G025082F04AtanSeries.hi = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanSeries_exact : atser q11EdgeS002G025082F04AtanRatio = q11EdgeS002G025082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082F04AtanRatio q11EdgeS002G025082F04AtanDown q11EdgeS002G025082F04AtanUp q11EdgeS002G025082F04AtanH0 q11EdgeS002G025082F04AtanP6 q11EdgeS002G025082F04AtanSeries
    q11EdgeS002G025082F04AtanDown_exact q11EdgeS002G025082F04AtanUp_exact q11EdgeS002G025082F04AtanH0_exact q11EdgeS002G025082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F04AtanDown = N3.frac (29442873411) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082F04AtanUp = N3.frac (7360718353) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G025082F04AtanH0 = N3.frac (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c79be3d018339c21
  have hBridge7 : q11EdgeS002G025082F04AtanP6 = N3.frac (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3228f886d4bc4d7e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29442873411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29442873411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (29442873411 : Int) * (141989810968464156818811169561881892165160367390816303937516805988687539956964129792114121465902468753699068590913767819571 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (4180588029996309482307109728923344881951969401602056800787208172409973936985899261336989824386044140387544614510880210728674441326681 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanH0) = N3.frac (4180588029996309482307109728923344881951969401602056800787208172409973936985899261336989824386044140387544614510880210728674441326681) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29442873411 : Int) * (424387223559813192733912027098783625938555315183653360783095656043655765669014581245061496352296425457563494902337189227105521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12495179300517336620472316820679887890588460209173512118041397229597353798253076040711520406010901913894839732904257670451220784742202131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanP6) = N3.frac (12495179300517336620472316820679887890588460209173512118041397229597353798253076040711520406010901913894839732904257670451220784742202131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12495179300517336620472316820679887890588460209173512118041397229597353798253076040711520406010901913894839732904257670451220784742202131 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12495179300517336620472316820679887890588460209173512118041397229597353798253076040711520406010901913894839732904257670451220784742202131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanP6) / (13 : Rat)) = N3.frac (12495179300517336620472316820679887890588460209173512118041397229597353798253076040711520406010901913894839732904257670451220784742202131) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4180588029996309482307109728923344881951969401602056800787208172409973936985899261336989824386044140387544614510880210728674441326681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12495179300517336620472316820679887890588460209173512118041397229597353798253076040711520406010901913894839732904257670451220784742202131 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanH0) - ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanP6) / (13 : Rat))) = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4180588029996309482307109728923344881951969401602056800787208172409973936985899261336989824386044140387544614510880210728674441326681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12495179300517336620472316820679887890588460209173512118041397229597353798253076040711520406010901913894839732904257670451220784742202131 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65702270538247152921690835249611232665270059105133277356057291710799974296155893427093397297011600428260480592460950477857646057446966637900227666268276781333 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanH0) + ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanP6) / (13 : Rat))) = N3.frac (65702270538247152921690835249611232665270059105133277356057291710799974296155893427093397297011600428260480592460950477857646057446966637900227666268276781333) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7360718353 : Int) * 1099511627776 - (29442873411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082F04AtanUp - q11EdgeS002G025082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((65702270538247152921690835249611232665270059105133277356057291710799974296155893427093397297011600428260480592460950477857646057446966637900227666268276781333 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanH0) + ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F04AtanUp - q11EdgeS002G025082F04AtanDown)) = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082F04AtanSeries.lo = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe9c39cb9c88dd1
  have hBridge52 : q11EdgeS002G025082F04AtanSeries.hi = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d4547e0f2ff2c4
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanH0) - ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanP6) / (13 : Rat))) = q11EdgeS002G025082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanH0) + ((q11EdgeS002G025082F04AtanDown * q11EdgeS002G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F04AtanUp - q11EdgeS002G025082F04AtanDown)) = q11EdgeS002G025082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e4fba7dce37d3da9 : q11EdgeS002G025082F04AtanShifted.lo = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d77c13050882875b : q11EdgeS002G025082F04AtanShifted.hi = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanShifted_exact : atanS q11EdgeS002G025082F04AtanReduced = q11EdgeS002G025082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082F04AtanReduced q11EdgeS002G025082F04AtanRatio q11EdgeS002G025082F04AtanIndex q11EdgeS002G025082F04AtanSeries q11EdgeS002G025082F04AtanShifted
    q11EdgeS002G025082F04AtanIndex_exact q11EdgeS002G025082F04AtanRatio_exact q11EdgeS002G025082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F04AtanSeries.lo = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe9c39cb9c88dd1
  have hBridge5 : q11EdgeS002G025082F04AtanSeries.hi = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d4547e0f2ff2c4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082F04AtanSeries.lo) = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082F04AtanSeries.hi) = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082F04AtanShifted.lo = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4fba7dce37d3da9
  have hBridge17 : q11EdgeS002G025082F04AtanShifted.hi = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d77c13050882875b
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082F04AtanSeries.lo) = q11EdgeS002G025082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082F04AtanSeries.hi) = q11EdgeS002G025082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cbd53b6b04a15ad9 : q11EdgeS002G025082F04AtanPositive.lo = N3.frac (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bb9a557de1b4797 : q11EdgeS002G025082F04AtanPositive.hi = N3.frac (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F04AtanPositive_exact : atanP q11EdgeS002G025082F04AtanMagnitude = q11EdgeS002G025082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082F04AtanMagnitude q11EdgeS002G025082F04AtanReduced q11EdgeS002G025082F04AtanShifted q11EdgeS002G025082F04AtanPositive
    q11EdgeS002G025082F04AtanReduced_exact q11EdgeS002G025082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F04AtanMagnitude = N3.frac (34675028539729645889501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (34675028539729645889501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33746495862079645889500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS002G025082F04AtanShifted.lo = N3.frac (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4fba7dce37d3da9
  have hBridge24 : q11EdgeS002G025082F04AtanShifted.hi = N3.frac (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d77c13050882875b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (65702270540479203135166769695049074684572173013743525028062746083664271522288034220349529715397619291950877351840226733609451792817211940510918790262274257173 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F04AtanShifted.hi) = N3.frac (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (65702270538247152920316365526554325637018104254858489688092561087790887963171339731837688379203762063782213347799751267329213686827498294150593379946634546923 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F04AtanShifted.lo) = N3.frac (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082F04AtanPositive.lo = N3.frac (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd53b6b04a15ad9
  have hBridge46 : q11EdgeS002G025082F04AtanPositive.hi = N3.frac (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bb9a557de1b4797
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F04AtanShifted.hi) = q11EdgeS002G025082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F04AtanShifted.lo) = q11EdgeS002G025082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082F04AtanValue_exact : atanI q11EdgeS002G025082F04AtanArgument = q11EdgeS002G025082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082F04AtanArgument q11EdgeS002G025082F04AtanMagnitude q11EdgeS002G025082F04AtanPositive q11EdgeS002G025082F04AtanValue
    q11EdgeS002G025082F04AtanMagnitude_exact q11EdgeS002G025082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F04AtanArgument = N3.frac (34675028539729645889501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (34675028539729645889501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34675028539729645889501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F04AtanPositive.lo = N3.frac (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd53b6b04a15ad9
  have hBridge10 : q11EdgeS002G025082F04AtanPositive.hi = N3.frac (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bb9a557de1b4797
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1697672987260 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44306227453649348168893384210350175398942140405782317175214052687536135360799006157843120598461904956731569570576894162050626342959578163930787051263440309843059503964094464 rfl
  have hInt13 : (72274996826708279107386830959180132190342349861735085425867183445055465984271709819059582522584073741650060963043126236151319726414621766252004400669872392472793770420906239 : Int) * 1099511627776 < ((1697672987260 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2503258239265480572295228454284492477755840852633509314397013876238577927787839976987641721798524490526110012447214853381180425646582956731810893264636490156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS002G025082F04AtanPositive.lo) = N3.frac (1697672987260) 1099511627776 := root129_rdn_cert (1697672987260 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1697672987262 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44306227739811936503246604188239414220215017807604699897131198314811581625325120456237665198134303288631359067133600279381614304319421410585107545248730578188546876477800447 rfl
  have hInt17 : (72274996826750852086877516040394621438867668321002568673926252136211463107578161576906529234630070739890297996157041211952828730294206759234900842393984582930423471569327873 : Int) * 1099511627776 ≤ (1697672987262 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2503257953102892237942008476395253656482963450811126592479868248963131663261725678593097122126126158626320515890508736050192464286739710077490399279346221811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS002G025082F04AtanPositive.hi) = N3.frac (1697672987262) 1099511627776 := root129_rup_cert (1697672987262 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082F04AtanValue.lo = N3.frac (424418246815) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G025082F04AtanValue.hi = N3.frac (848836493631) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697672987260 : Int) * 274877906944 = (424418246815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082F04AtanPositive.lo) = q11EdgeS002G025082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697672987262 : Int) * 549755813888 = (848836493631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082F04AtanPositive.hi) = q11EdgeS002G025082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082F04 : EV := ⟨⟨((7361159998433 : Rat) / 1099511627776), ((7361159998697 : Rat) / 1099511627776)⟩, ⟨((2122481287039 : Rat) / 1099511627776), ((2122481287077 : Rat) / 1099511627776)⟩, ⟨((424418246815 : Rat) / 274877906944), ((848836493631 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G025082F04AtU_exact : edge q11EdgeS002G025082F04U q11EdgeS002G025082Y = q11EdgeS002G025082F04 := by
  refine q11Edge082_exact q11EdgeS002G025082F04U q11EdgeS002G025082Y q11EdgeS002G025082F04LogArgument q11EdgeS002G025082F04AtanArgument q11EdgeS002G025082F04LogValue q11EdgeS002G025082F04AtanValue q11EdgeS002G025082F04
    q11EdgeS002G025082F04LogArgument_exact q11EdgeS002G025082F04AtanArgument_exact q11EdgeS002G025082F04LogValue_exact q11EdgeS002G025082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F04U = N3.frac (34675028539729645889501) (5032881635875131245000) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (5032881635875131245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032881635875131244999 rfl
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (34675028539729645889501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34675028539729645889501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082F04LogValue.lo = N3.frac (2122481287039) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G025082F04LogValue.hi = N3.frac (2122481287077) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2122481287039 : Int) * (1099511627776 : Int) = (2122481287039 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.lo) = N3.frac (2122481287039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2122481287077 : Int) * (1099511627776 : Int) = (2122481287077 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.hi) = N3.frac (2122481287077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082F04AtanValue.lo = N3.frac (424418246815) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G025082F04AtanValue.hi = N3.frac (848836493631) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2122481287039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022969659263 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.lo) - (1 : Rat)) = N3.frac (1022969659263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34675028539729645889501 : Int) * (1022969659263 : Int) * (5533711879865003273467587461120000 : Int) = (35471502130222036313722486519097763 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.lo) - (1 : Rat))) = N3.frac (35471502130222036313722486519097763) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (424418246815 : Int) * (9439328397695488662437888 : Int) = (2688907008451491090234375 : Int) * 4395529812991381 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.lo) = N3.frac (2688907008451491090234375) (9439328397695488662437888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35471502130222036313722486519097763 : Int) * 9439328397695488662437888 + (2688907008451491090234375 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (37047846974856638450461486519097763 : Int) * 5533711879865003273467587461120000 * 9439328397695488662437888 := rfl
  have hBridge57 : ((q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.lo)) = N3.frac (37047846974856638450461486519097763) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2122481287077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022969659301 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.hi) - (1 : Rat)) = N3.frac (1022969659301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34675028539729645889501 : Int) * (1022969659301 : Int) * (5533711879865003273467587461120000 : Int) = (35471502131539687398232213062898801 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.hi) - (1 : Rat))) = N3.frac (35471502131539687398232213062898801) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (848836493631 : Int) * (18878656795390977324875776 : Int) = (5377814016909317692734375 : Int) * 4395529812991381 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.hi) = N3.frac (5377814016909317692734375) (18878656795390977324875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35471502131539687398232213062898801 : Int) * 18878656795390977324875776 + (5377814016909317692734375 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (37047846976176146600326513062898801 : Int) * 5533711879865003273467587461120000 * 18878656795390977324875776 := rfl
  have hBridge77 : ((q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.hi)) = N3.frac (37047846976176146600326513062898801) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7361159998433 : Int) * 5533711879865003273467587461120000 ≤ (37047846974856638450461486519097763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5038906136213395235471858585305088 rfl
  have hInt80 : (37047846974856638450461486519097763 : Int) * 1099511627776 < ((7361159998433 : Int)+1) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494805743651608037995728875814911 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.lo))) = N3.frac (7361159998433) 1099511627776 := root129_rdn_cert (7361159998433 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7361159998697 : Int)-1) * 5533711879865003273467587461120000 < (37047846976176146600326513062898801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487235453511024181623009969176575 rfl
  have hInt84 : (37047846976176146600326513062898801 : Int) * 1099511627776 ≤ (7361159998697 : Int) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5046476426353979091844577491943424 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.hi))) = N3.frac (7361159998697) 1099511627776 := root129_rup_cert (7361159998697 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082F04.g.lo = N3.frac (7361159998433) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7361159998433 : Int) * 1099511627776 = (7361159998433 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.lo))) = q11EdgeS002G025082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082F04.g.hi = N3.frac (7361159998697) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7361159998697 : Int) * 1099511627776 = (7361159998697 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F04AtanValue.hi))) = q11EdgeS002G025082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082F04.l.lo = N3.frac (2122481287039) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2122481287039 : Int) * 1099511627776 = (2122481287039 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.lo) = q11EdgeS002G025082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082F04.l.hi = N3.frac (2122481287077) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2122481287077 : Int) * 1099511627776 = (2122481287077 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F04LogValue.hi) = q11EdgeS002G025082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082F04.a.lo = N3.frac (424418246815) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424418246815 : Int) * 274877906944 = (424418246815 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G025082F04AtanValue.lo = q11EdgeS002G025082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082F04.a.hi = N3.frac (848836493631) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848836493631 : Int) * 549755813888 = (848836493631 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G025082F04AtanValue.hi = q11EdgeS002G025082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082F04_exact : edge (q11EdgeS002G025082X + frequencyEdge 4) q11EdgeS002G025082Y = q11EdgeS002G025082F04 := by
  rw [q11EdgeS002G025082F04U_exact]
  exact q11EdgeS002G025082F04AtU_exact

end Li2Lean.P0.Q11Data
end
