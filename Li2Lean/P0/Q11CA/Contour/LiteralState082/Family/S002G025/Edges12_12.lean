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
def q11EdgeS002G025082F03U : Rat := ((29642146903854514644501 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082F03LogArgument : Rat := ((879519046003155667465379621538472670409539001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082F03AtanArgument : Rat := ((9880715634618171548167 : Rat) / 309510892550000000000)
theorem q11EdgeS002G025082F03U_exact : q11EdgeS002G025082X + frequencyEdge 3 = q11EdgeS002G025082F03U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 2 + (7 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (29642146903854514644501 : Int) * 5032881635875131245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G025082X + frequencyEdge 3) = N3.frac (29642146903854514644501) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082F03U = N3.frac (29642146903854514644501) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29642146903854514644501 : Int) * 5032881635875131245000 = (29642146903854514644501 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X + frequencyEdge 3) = q11EdgeS002G025082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082F03LogArgument_exact : q11EdgeS002G025082F03U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082F03LogArgument := by
  have hBridge1 : q11EdgeS002G025082F03U = N3.frac (29642146903854514644501) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29642146903854514644501 : Int) * (29642146903854514644501 : Int) * (25329897560729137168116225845975250025000000 : Int) = (878656873069691788655857121538472670409539001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082F03U * q11EdgeS002G025082F03U) = N3.frac (878656873069691788655857121538472670409539001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03U ^ 2) = (q11EdgeS002G025082F03U * q11EdgeS002G025082F03U) := pow_two q11EdgeS002G025082F03U
  have hBridge8 : (q11EdgeS002G025082F03U ^ 2) = N3.frac (878656873069691788655857121538472670409539001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((878656873069691788655857121538472670409539001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (879519046003155667465379621538472670409539001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082F03U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (879519046003155667465379621538472670409539001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082F03LogArgument = N3.frac (879519046003155667465379621538472670409539001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (879519046003155667465379621538472670409539001 : Int) * 25329897560729137168116225845975250025000000 = (879519046003155667465379621538472670409539001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082F03U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082F03AtanArgument_exact : q11EdgeS002G025082F03U / q11EdgeS002G025082Y = q11EdgeS002G025082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G025082F03U = N3.frac (29642146903854514644501) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29642146903854514644501 : Int) * 4395529812991381 * (309510892550000000000 : Int) = (9880715634618171548167 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082F03U / q11EdgeS002G025082Y) = N3.frac (9880715634618171548167) (309510892550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082F03AtanArgument = N3.frac (9880715634618171548167) (309510892550000000000) := rfl
  have hInt10 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9880715634618171548167 : Int) * 309510892550000000000 = (9880715634618171548167 : Int) * 309510892550000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082F03U / q11EdgeS002G025082Y) = q11EdgeS002G025082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082F03LogK : Int := 5
def q11EdgeS002G025082F03LogDown : Rat := ((1193058291605 : Rat) / 1099511627776)
def q11EdgeS002G025082F03LogUp : Rat := ((596529145803 : Rat) / 549755813888)
def q11EdgeS002G025082F03LogY : Rat := ((93546663829 : Rat) / 2292569919381)
theorem q11EdgeS002G025082F03LogK_exact : logRed q11EdgeS002G025082F03LogArgument = q11EdgeS002G025082F03LogK := by
  have hBridge1 : q11EdgeS002G025082F03LogArgument = N3.frac (879519046003155667465379621538472670409539001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8979745374518193091164381200938880038538999 : Int) * 879519046003155667465379621538472670409539001 + (311799803619898499174184566014750433660717326 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082F03LogArgument.num = (879519046003155667465379621538472670409539001 : Int) ∧ q11EdgeS002G025082F03LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (-8979745374518193091164381200938880038538999) (311799803619898499174184566014750433660717326) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 879519046003155667465379621538472670409539001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (879519046003155667465379621538472670409539001 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 879519046003155667465379621538472670409539001 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (879519046003155667465379621538472670409539001 : Int) * 1 * (810556721943332389379719227071208000800000000 : Int) = (879519046003155667465379621538472670409539001 : Int) * 25329897560729137168116225845975250025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082F03LogArgument / pow2z (5 : Int)) = N3.frac (879519046003155667465379621538472670409539001) (810556721943332389379719227071208000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (810556721943332389379719227071208000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810556721943332389379719227071208000799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (879519046003155667465379621538472670409539001 : Int) * 3 ≤ (4 : Int) * 810556721943332389379719227071208000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 603669749763862555122738043669413991971382997 rfl
  have hBridge42 : (q11EdgeS002G025082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (810556721943332389379719227071208000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810556721943332389379719227071208000799999999 rfl
  have hInt45 : (2 : Int) * 810556721943332389379719227071208000800000000 ≤ (879519046003155667465379621538472670409539001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017443694122802223636700410473002009628617003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G025082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 879519046003155667465379621538472670409539001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G025082F03LogDown_exact : rdn (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK) = q11EdgeS002G025082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogArgument = N3.frac (879519046003155667465379621538472670409539001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810556721943332389379719227071208000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879519046003155667465379621538472670409539001 : Int) * 1 * (810556721943332389379719227071208000800000000 : Int) = (879519046003155667465379621538472670409539001 : Int) * 25329897560729137168116225845975250025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK) = N3.frac (879519046003155667465379621538472670409539001) (810556721943332389379719227071208000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810556721943332389379719227071208000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193058291605 : Int) * 810556721943332389379719227071208000800000000 ≤ (879519046003155667465379621538472670409539001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263158673548845119398430132826302263266891776 rfl
  have hInt18 : (879519046003155667465379621538472670409539001 : Int) * 1099511627776 < ((1193058291605 : Int)+1) * 810556721943332389379719227071208000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547398048394487269981289094244905737533108223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK)) = N3.frac (1193058291605) 1099511627776 := root129_rdn_cert (1193058291605 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F03LogDown = N3.frac (1193058291605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193058291605 : Int) * 1099511627776 = (1193058291605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK)) = q11EdgeS002G025082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F03LogUp_exact : rup (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK) = q11EdgeS002G025082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogArgument = N3.frac (879519046003155667465379621538472670409539001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810556721943332389379719227071208000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879519046003155667465379621538472670409539001 : Int) * 1 * (810556721943332389379719227071208000800000000 : Int) = (879519046003155667465379621538472670409539001 : Int) * 25329897560729137168116225845975250025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK) = N3.frac (879519046003155667465379621538472670409539001) (810556721943332389379719227071208000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810556721943332389379719227071208000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193058291606 : Int)-1) * 810556721943332389379719227071208000800000000 < (879519046003155667465379621538472670409539001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263158673548845119398430132826302263266891775 rfl
  have hInt18 : (879519046003155667465379621538472670409539001 : Int) * 1099511627776 ≤ (1193058291606 : Int) * 810556721943332389379719227071208000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547398048394487269981289094244905737533108224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK)) = N3.frac (1193058291606) 1099511627776 := root129_rup_cert (1193058291606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F03LogUp = N3.frac (596529145803) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193058291606 : Int) * 549755813888 = (596529145803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082F03LogArgument / pow2z q11EdgeS002G025082F03LogK)) = q11EdgeS002G025082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F03LogY_exact : logCoordinate q11EdgeS002G025082F03LogDown = q11EdgeS002G025082F03LogY := by
  have hBridge1 : q11EdgeS002G025082F03LogDown = N3.frac (1193058291605) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1193058291605 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93546663829 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082F03LogDown - (1 : Rat)) = N3.frac (93546663829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1193058291605 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292569919381 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082F03LogDown + (1 : Rat)) = N3.frac (2292569919381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93546663829 : Int) * 1099511627776 * (2292569919381 : Int) = (93546663829 : Int) * 1099511627776 * (2292569919381 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082F03LogDown - (1 : Rat)) / (q11EdgeS002G025082F03LogDown + (1 : Rat))) = N3.frac (93546663829) (2292569919381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082F03LogDown = ((q11EdgeS002G025082F03LogDown - (1 : Rat)) / (q11EdgeS002G025082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082F03LogDown = N3.frac (93546663829) (2292569919381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt23 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93546663829 : Int) * 2292569919381 = (93546663829 : Int) * 2292569919381 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082F03LogDown = q11EdgeS002G025082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082F03LogH0 : Rat := ((73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892 : Rat) / 73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685)
def q11EdgeS002G025082F03LogH1 : Rat := ((4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727 : Rat) / 13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085)
def q11EdgeS002G025082F03LogH2 : Rat := ((532995850574977004448364742978139236976515343334632221317124675408500483552 : Rat) / 2661809516273171764645381740629787875093170696519367345814576260362301908485)
def q11EdgeS002G025082F03LogH3 : Rat := ((14488604533782636225005694346341986724845276725931 : Rat) / 101288884793521016407159579071074987135681151850377)
def q11EdgeS002G025082F03LogH4 : Rat := ((2144200147873276913560220 : Rat) / 19271548395918884411218257)
def q11EdgeS002G025082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F03LogP1 : Rat := ((8750978313535936941241 : Rat) / 5255876835250604839423161)
def q11EdgeS002G025082F03LogP2 : Rat := ((76579621443976271069158321017852759086620081 : Rat) / 27624241307323913565588976110293178309731223231921)
def q11EdgeS002G025082F03LogP3 : Rat := ((670146606515027940690892124752111371932897186759898988180187660521 : Rat) / 145189609978536641707929913125261156823263856173783673408067796019761922281)
def q11EdgeS002G025082F03LogP4 : Rat := ((5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561 : Rat) / 763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241)
def q11EdgeS002G025082F03LogP5 : Rat := ((51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201 : Rat) / 4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801)
def q11EdgeS002G025082F03LogP6 : Rat := ((449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441 : Rat) / 21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961)
theorem q11EdgeS002G025082F03LogH6_exact : hsum (q11EdgeS002G025082F03LogY ^ 2) 6 0 = q11EdgeS002G025082F03LogH6 := by
  have hBridge1 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt2 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge6 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge8 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082F03LogH5_exact : hsum (q11EdgeS002G025082F03LogY ^ 2) 5 1 = q11EdgeS002G025082F03LogH5 := by
  have hBridge1 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt2 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge6 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge8 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8750978313535936941241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5255876835250604839423161 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH6)) = q11EdgeS002G025082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 5 0 q11EdgeS002G025082F03LogH6 q11EdgeS002G025082F03LogH5 q11EdgeS002G025082F03LogH6_exact hBridge32
theorem q11EdgeS002G025082F03LogH4_exact : hsum (q11EdgeS002G025082F03LogY ^ 2) 4 2 = q11EdgeS002G025082F03LogH4 := by
  have hBridge1 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt2 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge6 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge8 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogH4 = N3.frac (2144200147873276913560220) (19271548395918884411218257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57814645187756653233654771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8750978313535936941241 : Int) * (1 : Int) * (57814645187756653233654771 : Int) = (8750978313535936941241 : Int) * 5255876835250604839423161 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH5) = N3.frac (8750978313535936941241) (57814645187756653233654771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57814645187756653233654771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19271548395918884411218257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57814645187756653233654771 + (8750978313535936941241 : Int) * 9) * (19271548395918884411218257 : Int) = (2144200147873276913560220 : Int) * 9 * 57814645187756653233654771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH5)) = N3.frac (2144200147873276913560220) (19271548395918884411218257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19271548395918884411218257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19271548395918884411218257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2144200147873276913560220 : Int) * 19271548395918884411218257 = (2144200147873276913560220 : Int) * 19271548395918884411218257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH5)) = q11EdgeS002G025082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 4 1 q11EdgeS002G025082F03LogH5 q11EdgeS002G025082F03LogH4 q11EdgeS002G025082F03LogH5_exact hBridge32
theorem q11EdgeS002G025082F03LogH3_exact : hsum (q11EdgeS002G025082F03LogY ^ 2) 3 3 = q11EdgeS002G025082F03LogH3 := by
  have hBridge1 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt2 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge6 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge8 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogH3 = N3.frac (14488604533782636225005694346341986724845276725931) (101288884793521016407159579071074987135681151850377) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F03LogH4 = N3.frac (2144200147873276913560220) (19271548395918884411218257) := rfl
  have hInt19 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19271548395918884411218257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101288884793521016407159579071074987135681151850377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8750978313535936941241 : Int) * (2144200147873276913560220 : Int) * (101288884793521016407159579071074987135681151850377 : Int) = (18763848993919595411468764759845705462255033020 : Int) * 5255876835250604839423161 * 19271548395918884411218257 := rfl
  have hBridge23 : ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH4) = N3.frac (18763848993919595411468764759845705462255033020) (101288884793521016407159579071074987135681151850377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101288884793521016407159579071074987135681151850377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101288884793521016407159579071074987135681151850377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101288884793521016407159579071074987135681151850377 + (18763848993919595411468764759845705462255033020 : Int) * 7) * (101288884793521016407159579071074987135681151850377 : Int) = (14488604533782636225005694346341986724845276725931 : Int) * 7 * 101288884793521016407159579071074987135681151850377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH4)) = N3.frac (14488604533782636225005694346341986724845276725931) (101288884793521016407159579071074987135681151850377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101288884793521016407159579071074987135681151850377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101288884793521016407159579071074987135681151850377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14488604533782636225005694346341986724845276725931 : Int) * 101288884793521016407159579071074987135681151850377 = (14488604533782636225005694346341986724845276725931 : Int) * 101288884793521016407159579071074987135681151850377 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH4)) = q11EdgeS002G025082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 3 2 q11EdgeS002G025082F03LogH4 q11EdgeS002G025082F03LogH3 q11EdgeS002G025082F03LogH4_exact hBridge32
theorem q11EdgeS002G025082F03LogH2_exact : hsum (q11EdgeS002G025082F03LogY ^ 2) 2 4 = q11EdgeS002G025082F03LogH2 := by
  have hBridge1 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt2 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge6 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge8 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogH2 = N3.frac (532995850574977004448364742978139236976515343334632221317124675408500483552) (2661809516273171764645381740629787875093170696519367345814576260362301908485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F03LogH3 = N3.frac (14488604533782636225005694346341986724845276725931) (101288884793521016407159579071074987135681151850377) := rfl
  have hInt19 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101288884793521016407159579071074987135681151850377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (532361903254634352929076348125957575018634139303873469162915252072460381697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8750978313535936941241 : Int) * (14488604533782636225005694346341986724845276725931 : Int) * (532361903254634352929076348125957575018634139303873469162915252072460381697 : Int) = (126789464068530303857678970436332391576240806151750430841884667208020371 : Int) * 5255876835250604839423161 * 101288884793521016407159579071074987135681151850377 := rfl
  have hBridge23 : ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH3) = N3.frac (126789464068530303857678970436332391576240806151750430841884667208020371) (532361903254634352929076348125957575018634139303873469162915252072460381697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (532361903254634352929076348125957575018634139303873469162915252072460381697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2661809516273171764645381740629787875093170696519367345814576260362301908485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 532361903254634352929076348125957575018634139303873469162915252072460381697 + (126789464068530303857678970436332391576240806151750430841884667208020371 : Int) * 5) * (2661809516273171764645381740629787875093170696519367345814576260362301908485 : Int) = (532995850574977004448364742978139236976515343334632221317124675408500483552 : Int) * 5 * 532361903254634352929076348125957575018634139303873469162915252072460381697 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH3)) = N3.frac (532995850574977004448364742978139236976515343334632221317124675408500483552) (2661809516273171764645381740629787875093170696519367345814576260362301908485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2661809516273171764645381740629787875093170696519367345814576260362301908485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2661809516273171764645381740629787875093170696519367345814576260362301908485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (532995850574977004448364742978139236976515343334632221317124675408500483552 : Int) * 2661809516273171764645381740629787875093170696519367345814576260362301908485 = (532995850574977004448364742978139236976515343334632221317124675408500483552 : Int) * 2661809516273171764645381740629787875093170696519367345814576260362301908485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH3)) = q11EdgeS002G025082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 2 3 q11EdgeS002G025082F03LogH3 q11EdgeS002G025082F03LogH2 q11EdgeS002G025082F03LogH3_exact hBridge32
theorem q11EdgeS002G025082F03LogH1_exact : hsum (q11EdgeS002G025082F03LogY ^ 2) 1 5 = q11EdgeS002G025082F03LogH1 := by
  have hBridge1 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt2 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge6 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge8 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogH1 = N3.frac (4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727) (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F03LogH2 = N3.frac (532995850574977004448364742978139236976515343334632221317124675408500483552) (2661809516273171764645381740629787875093170696519367345814576260362301908485) := rfl
  have hInt19 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2661809516273171764645381740629787875093170696519367345814576260362301908485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8750978313535936941241 : Int) * (532995850574977004448364742978139236976515343334632221317124675408500483552 : Int) * (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) = (4664235129586264512252642661013484946751864535428114948634842059813333302205041929101328310968032 : Int) * 5255876835250604839423161 * 2661809516273171764645381740629787875093170696519367345814576260362301908485 := rfl
  have hBridge23 : ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH2) = N3.frac (4664235129586264512252642661013484946751864535428114948634842059813333302205041929101328310968032) (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 + (4664235129586264512252642661013484946751864535428114948634842059813333302205041929101328310968032 : Int) * 3) * (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) = (4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727 : Int) * 3 * 13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH2)) = N3.frac (4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727) (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727 : Int) * 13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 = (4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727 : Int) * 13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH2)) = q11EdgeS002G025082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 1 4 q11EdgeS002G025082F03LogH2 q11EdgeS002G025082F03LogH1 q11EdgeS002G025082F03LogH2_exact hBridge32
theorem q11EdgeS002G025082F03LogH0_exact : hsum (q11EdgeS002G025082F03LogY ^ 2) 0 6 = q11EdgeS002G025082F03LogH0 := by
  have hBridge1 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt2 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge6 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge8 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F03LogH0 = N3.frac (73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892) (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F03LogH1 = N3.frac (4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727) (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085) := rfl
  have hInt19 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8750978313535936941241 : Int) * (4668045227272846716571057291701698092936499018643920041993741739182714173664258409039584060581441727 : Int) * (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) = (40849962550469615631165838224575817389304738966032757188492503980358736297175736514187282801315962429169182870138264563207 : Int) * 5255876835250604839423161 * 13990142976429781356176413947122053823969241462325475781135320691368702521086160101331448196811421085 := rfl
  have hBridge23 : ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH1) = N3.frac (40849962550469615631165838224575817389304738966032757188492503980358736297175736514187282801315962429169182870138264563207) (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 + (40849962550469615631165838224575817389304738966032757188492503980358736297175736514187282801315962429169182870138264563207 : Int) * 1) * (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) = (73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892 : Int) * 1 * 73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH1)) = N3.frac (73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892) (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892 : Int) * 73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 = (73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892 : Int) * 73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F03LogY ^ 2) * q11EdgeS002G025082F03LogH1)) = q11EdgeS002G025082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 0 5 q11EdgeS002G025082F03LogH1 q11EdgeS002G025082F03LogH0 q11EdgeS002G025082F03LogH1_exact hBridge32
theorem q11EdgeS002G025082F03LogP0_exact : (q11EdgeS002G025082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F03LogP0 := by
  have hBridge1 : q11EdgeS002G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082F03LogP1_exact : (q11EdgeS002G025082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F03LogP1 := by
  have hBridge1 : q11EdgeS002G025082F03LogP1 = N3.frac (8750978313535936941241) (5255876835250604839423161) := rfl
  have hBridge2 : q11EdgeS002G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt4 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge8 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge10 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8750978313535936941241 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 1 * 5255876835250604839423161 := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogP0 * (q11EdgeS002G025082F03LogY ^ 2)) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8750978313535936941241 : Int) * 5255876835250604839423161 = (8750978313535936941241 : Int) * 5255876835250604839423161 := rfl
  have hBridge19 : (q11EdgeS002G025082F03LogP0 * (q11EdgeS002G025082F03LogY ^ 2)) = q11EdgeS002G025082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 0 q11EdgeS002G025082F03LogP0 q11EdgeS002G025082F03LogP1 q11EdgeS002G025082F03LogP0_exact hBridge19
theorem q11EdgeS002G025082F03LogP2_exact : (q11EdgeS002G025082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F03LogP2 := by
  have hBridge1 : q11EdgeS002G025082F03LogP2 = N3.frac (76579621443976271069158321017852759086620081) (27624241307323913565588976110293178309731223231921) := rfl
  have hBridge2 : q11EdgeS002G025082F03LogP1 = N3.frac (8750978313535936941241) (5255876835250604839423161) := rfl
  have hBridge3 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt4 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge8 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge10 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge9.trans hBridge8
  have hInt11 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27624241307323913565588976110293178309731223231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8750978313535936941241 : Int) * (8750978313535936941241 : Int) * (27624241307323913565588976110293178309731223231921 : Int) = (76579621443976271069158321017852759086620081 : Int) * 5255876835250604839423161 * 5255876835250604839423161 := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogP1 * (q11EdgeS002G025082F03LogY ^ 2)) = N3.frac (76579621443976271069158321017852759086620081) (27624241307323913565588976110293178309731223231921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27624241307323913565588976110293178309731223231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27624241307323913565588976110293178309731223231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76579621443976271069158321017852759086620081 : Int) * 27624241307323913565588976110293178309731223231921 = (76579621443976271069158321017852759086620081 : Int) * 27624241307323913565588976110293178309731223231921 := rfl
  have hBridge19 : (q11EdgeS002G025082F03LogP1 * (q11EdgeS002G025082F03LogY ^ 2)) = q11EdgeS002G025082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 1 q11EdgeS002G025082F03LogP1 q11EdgeS002G025082F03LogP2 q11EdgeS002G025082F03LogP1_exact hBridge19
theorem q11EdgeS002G025082F03LogP3_exact : (q11EdgeS002G025082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F03LogP3 := by
  have hBridge1 : q11EdgeS002G025082F03LogP3 = N3.frac (670146606515027940690892124752111371932897186759898988180187660521) (145189609978536641707929913125261156823263856173783673408067796019761922281) := rfl
  have hBridge2 : q11EdgeS002G025082F03LogP2 = N3.frac (76579621443976271069158321017852759086620081) (27624241307323913565588976110293178309731223231921) := rfl
  have hBridge3 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt4 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge8 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge10 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge9.trans hBridge8
  have hInt11 : (27624241307323913565588976110293178309731223231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145189609978536641707929913125261156823263856173783673408067796019761922281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76579621443976271069158321017852759086620081 : Int) * (8750978313535936941241 : Int) * (145189609978536641707929913125261156823263856173783673408067796019761922281 : Int) = (670146606515027940690892124752111371932897186759898988180187660521 : Int) * 27624241307323913565588976110293178309731223231921 * 5255876835250604839423161 := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogP2 * (q11EdgeS002G025082F03LogY ^ 2)) = N3.frac (670146606515027940690892124752111371932897186759898988180187660521) (145189609978536641707929913125261156823263856173783673408067796019761922281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145189609978536641707929913125261156823263856173783673408067796019761922281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145189609978536641707929913125261156823263856173783673408067796019761922281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (670146606515027940690892124752111371932897186759898988180187660521 : Int) * 145189609978536641707929913125261156823263856173783673408067796019761922281 = (670146606515027940690892124752111371932897186759898988180187660521 : Int) * 145189609978536641707929913125261156823263856173783673408067796019761922281 := rfl
  have hBridge19 : (q11EdgeS002G025082F03LogP2 * (q11EdgeS002G025082F03LogY ^ 2)) = q11EdgeS002G025082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 2 q11EdgeS002G025082F03LogP2 q11EdgeS002G025082F03LogP3 q11EdgeS002G025082F03LogP2_exact hBridge19
theorem q11EdgeS002G025082F03LogP4_exact : (q11EdgeS002G025082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F03LogP4 := by
  have hBridge1 : q11EdgeS002G025082F03LogP4 = N3.frac (5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561) (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241) := rfl
  have hBridge2 : q11EdgeS002G025082F03LogP3 = N3.frac (670146606515027940690892124752111371932897186759898988180187660521) (145189609978536641707929913125261156823263856173783673408067796019761922281) := rfl
  have hBridge3 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt4 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge8 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge10 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge9.trans hBridge8
  have hInt11 : (145189609978536641707929913125261156823263856173783673408067796019761922281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (670146606515027940690892124752111371932897186759898988180187660521 : Int) * (8750978313535936941241 : Int) * (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 : Int) = (5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561 : Int) * 145189609978536641707929913125261156823263856173783673408067796019761922281 * 5255876835250604839423161 := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogP3 * (q11EdgeS002G025082F03LogY ^ 2)) = N3.frac (5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561) (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561 : Int) * 763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 = (5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561 : Int) * 763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 := rfl
  have hBridge19 : (q11EdgeS002G025082F03LogP3 * (q11EdgeS002G025082F03LogY ^ 2)) = q11EdgeS002G025082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 3 q11EdgeS002G025082F03LogP3 q11EdgeS002G025082F03LogP4 q11EdgeS002G025082F03LogP3_exact hBridge19
theorem q11EdgeS002G025082F03LogP5_exact : (q11EdgeS002G025082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F03LogP5 := by
  have hBridge1 : q11EdgeS002G025082F03LogP5 = N3.frac (51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201) (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801) := rfl
  have hBridge2 : q11EdgeS002G025082F03LogP4 = N3.frac (5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561) (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241) := rfl
  have hBridge3 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt4 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge8 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge10 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge9.trans hBridge8
  have hInt11 : (763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5864438420502710340053747297561745002352602126624875799810899740692897868809996432446561 : Int) * (8750978313535936941241 : Int) * (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 : Int) = (51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201 : Int) * 763098707805260801245986215297566572216504079763207769880108401347383773877426914618078992553350241 * 5255876835250604839423161 := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogP4 * (q11EdgeS002G025082F03LogY ^ 2)) = N3.frac (51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201) (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201 : Int) * 4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 = (51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201 : Int) * 4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 := rfl
  have hBridge19 : (q11EdgeS002G025082F03LogP4 * (q11EdgeS002G025082F03LogY ^ 2)) = q11EdgeS002G025082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 4 q11EdgeS002G025082F03LogP4 q11EdgeS002G025082F03LogP5 q11EdgeS002G025082F03LogP4_exact hBridge19
theorem q11EdgeS002G025082F03LogP6_exact : (q11EdgeS002G025082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F03LogP6 := by
  have hBridge1 : q11EdgeS002G025082F03LogP6 = N3.frac (449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441) (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961) := rfl
  have hBridge2 : q11EdgeS002G025082F03LogP5 = N3.frac (51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201) (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801) := rfl
  have hBridge3 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hInt4 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge8 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge10 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge9.trans hBridge8
  have hInt11 : (4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51319573438886161932711621776543816588218966663107239943164120834993049896319269639689662027041125188529522201 : Int) * (8750978313535936941241 : Int) * (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 : Int) = (449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441 : Int) * 4010752821363340165535877124454646119579997178284068449322482398121629543309691294893009491971167316348382695624284440331801 * 5255876835250604839423161 := rfl
  have hBridge15 : (q11EdgeS002G025082F03LogP5 * (q11EdgeS002G025082F03LogY ^ 2)) = N3.frac (449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441) (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441 : Int) * 21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 = (449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441 : Int) * 21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 := rfl
  have hBridge19 : (q11EdgeS002G025082F03LogP5 * (q11EdgeS002G025082F03LogY ^ 2)) = q11EdgeS002G025082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03LogY ^ 2) 5 q11EdgeS002G025082F03LogP5 q11EdgeS002G025082F03LogP6 q11EdgeS002G025082F03LogP5_exact hBridge19
def q11EdgeS002G025082F03LogPositive : QI := ⟨((1950198166465 : Rat) / 549755813888), ((975099083233 : Rat) / 274877906944)⟩
theorem q11EdgeS002G025082F03LogPositive_exact : logPos q11EdgeS002G025082F03LogArgument q11EdgeS002G025082F03LogK = q11EdgeS002G025082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082F03LogArgument q11EdgeS002G025082F03LogK q11EdgeS002G025082F03LogDown q11EdgeS002G025082F03LogUp q11EdgeS002G025082F03LogY q11EdgeS002G025082F03LogH0 q11EdgeS002G025082F03LogP6 q11EdgeS002G025082F03LogPositive
    q11EdgeS002G025082F03LogDown_exact q11EdgeS002G025082F03LogUp_exact q11EdgeS002G025082F03LogY_exact q11EdgeS002G025082F03LogH0_exact q11EdgeS002G025082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F03LogDown = N3.frac (1193058291605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082F03LogUp = N3.frac (596529145803) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G025082F03LogY = N3.frac (93546663829) (2292569919381) := rfl
  have hBridge7 : q11EdgeS002G025082F03LogH0 = N3.frac (73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892) (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685) := rfl
  have hBridge8 : q11EdgeS002G025082F03LogP6 = N3.frac (449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441) (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1193058291605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193058291604 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2292569919381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292569919380 rfl
  have hInt15 : (0 : Int) * 2292569919381 ≤ (93546663829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93546663829 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G025082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93546663829 : Int) * (73571318354211705983788913119893088009689253007507287661434003136210233696974849476219361302272716762149518602648686337312892 : Int) * (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 : Int) = (6882351385537780005962089179323926276463111245847411452131766259452790428720434098219769321604797488627334368156158489785074407111783468 : Int) * 2292569919381 * 73530468391661236368157747281668512192299948268541254904245510632229874960677673739705174019471400799720349419778548072749685 := rfl
  have hBridge21 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0) = N3.frac (6882351385537780005962089179323926276463111245847411452131766259452790428720434098219769321604797488627334368156158489785074407111783468) (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6882351385537780005962089179323926276463111245847411452131766259452790428720434098219769321604797488627334368156158489785074407111783468 : Int) * (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 : Int) = (13764702771075560011924178358647852552926222491694822904263532518905580857440868196439538643209594977254668736312316979570148814223566936 : Int) * 1 * 168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) = N3.frac (13764702771075560011924178358647852552926222491694822904263532518905580857440868196439538643209594977254668736312316979570148814223566936) (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48327426275960991221664503688265756266491837918147190269432511299417463523365632187810692601806290716682133309862797666485866322957356489038562433557624386727141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93546663829 : Int) * (449096474223607689163595084721813150493607208027023623365284016722636868755979921179850598003998899723201373604458498500031141991441 : Int) * (48327426275960991221664503688265756266491837918147190269432511299417463523365632187810692601806290716682133309862797666485866322957356489038562433557624386727141 : Int) = (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589 : Int) * 2292569919381 * 21080022845719586761028831737154870771309213952169272859440331136950025278678391556019637985559213229903708367234092099491460366252458924240284242961 := rfl
  have hBridge31 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) = N3.frac (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589) (48327426275960991221664503688265756266491837918147190269432511299417463523365632187810692601806290716682133309862797666485866322957356489038562433557624386727141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2292569919381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93546663829 : Int) * (93546663829 : Int) * (5255876835250604839423161 : Int) = (8750978313535936941241 : Int) * 2292569919381 * 2292569919381 := rfl
  have hBridge36 : (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) = N3.frac (8750978313535936941241) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G025082F03LogY ^ 2) = (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogY) := pow_two q11EdgeS002G025082F03LogY
  have hBridge38 : (q11EdgeS002G025082F03LogY ^ 2) = N3.frac (8750978313535936941241) (5255876835250604839423161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5255876835250604839423161 - (8750978313535936941241 : Int) * 1) * (5255876835250604839423161 : Int) = (5247125856937068902481920 : Int) * 1 * 5255876835250604839423161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2)) = N3.frac (5247125856937068902481920) (5255876835250604839423161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48327426275960991221664503688265756266491837918147190269432511299417463523365632187810692601806290716682133309862797666485866322957356489038562433557624386727141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5255876835250604839423161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48246961631802377369518832794024918026548191693228254129038028174133272004561215481353113046851440609448679339113337915558789546391758015626093941922142376427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5247125856937068902481920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589 : Int) * 5255876835250604839423161 * (48246961631802377369518832794024918026548191693228254129038028174133272004561215481353113046851440609448679339113337915558789546391758015626093941922142376427520 : Int) = (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589 : Int) * 48327426275960991221664503688265756266491837918147190269432511299417463523365632187810692601806290716682133309862797666485866322957356489038562433557624386727141 * (5247125856937068902481920 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))) = N3.frac (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589) (48246961631802377369518832794024918026548191693228254129038028174133272004561215481353113046851440609448679339113337915558789546391758015626093941922142376427520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48246961631802377369518832794024918026548191693228254129038028174133272004561215481353113046851440609448679339113337915558789546391758015626093941922142376427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589 : Int) * (24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 : Int) = (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589 : Int) * 1 * 48246961631802377369518832794024918026548191693228254129038028174133272004561215481353113046851440609448679339113337915558789546391758015626093941922142376427520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2)))) = N3.frac (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589) (24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G025082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G025082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G025082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G025082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596529145803 : Int) * 1099511627776 - (1193058291605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G025082F03LogUp - q11EdgeS002G025082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193058291605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1193058291605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1193058291605 : Int) = (1 : Int) * 1099511627776 * (1193058291605 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G025082F03LogUp - q11EdgeS002G025082F03LogDown) / q11EdgeS002G025082F03LogDown) = N3.frac (1) (1193058291605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13764702771075560011924178358647852552926222491694822904263532518905580857440868196439538643209594977254668736312316979570148814223566936 : Int) * 24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 - (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589 : Int) * 168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985) * (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 : Int) = (21667538346949167973952346843983810668191567447252092248227123392080217552648368001514809776398215664894939142974917808981449059501236941954693110190228649775657 : Int) * 168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 * 24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) = N3.frac (21667538346949167973952346843983810668191567447252092248227123392080217552648368001514809776398215664894939142974917808981449059501236941954693110190228649775657) (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G025082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21667538346949167973952346843983810668191567447252092248227123392080217552648368001514809776398215664894939142974917808981449059501236941954693110190228649775657 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360) * (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 : Int) = (17954431296402173220786261958391570088924826437606181678925005485339324456801902836030764377018503372407562652049861795199200032720392703980599779818556305487516977021417098437 : Int) * 265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) + ((q11EdgeS002G025082F03LogK : Rat) * L2.lo)) = N3.frac (17954431296402173220786261958391570088924826437606181678925005485339324456801902836030764377018503372407562652049861795199200032720392703980599779818556305487516977021417098437) (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (53071657794982615106470716073427409829203010862551079541941830991546599205017337029488424351536584670393547273024671707114668501030933817188703336114356614070272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13764702771075560011924178358647852552926222491694822904263532518905580857440868196439538643209594977254668736312316979570148814223566936 : Int) * 24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 + (42011476900984992273766355575548228772576858902875249242393733581459325495956847120085400939924703470092200048247313174764513985904296822287589 : Int) * 168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985) * (53071657794982615106470716073427409829203010862551079541941830991546599205017337029488424351536584670393547273024671707114668501030933817188703336114356614070272 : Int) = (4333507669389833779640967733130728138210278021862625048983603851067140177062101358723994137489770461354751964263678830201970024188425357354800160016951748020523 : Int) * 168573739992717969393210191921025352895867307970980095294298701184762422778860525030562511580528125055650020396646856082016978263443144985 * 24123480815901188684759416397012459013274095846614127064519014087066636002280607740676556523425720304724339669556668957779394773195879007813046970961071188213760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) = N3.frac (4333507669389833779640967733130728138210278021862625048983603851067140177062101358723994137489770461354751964263678830201970024188425357354800160016951748020523) (53071657794982615106470716073427409829203010862551079541941830991546599205017337029488424351536584670393547273024671707114668501030933817188703336114356614070272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (53071657794982615106470716073427409829203010862551079541941830991546599205017337029488424351536584670393547273024671707114668501030933817188703336114356614070272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193058291605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4333507669389833779640967733130728138210278021862625048983603851067140177062101358723994137489770461354751964263678830201970024188425357354800160016951748020523 : Int) * 1193058291605 + (1 : Int) * 53071657794982615106470716073427409829203010862551079541941830991546599205017337029488424351536584670393547273024671707114668501030933817188703336114356614070272) * (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 : Int) = (21667538347171587442916456495550457353196830049554925123970589764552256840564931695056877612039440841881955016461218604424351864025692339012049418601022085426647 : Int) * 53071657794982615106470716073427409829203010862551079541941830991546599205017337029488424351536584670393547273024671707114668501030933817188703336114356614070272 * 1193058291605 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) + ((q11EdgeS002G025082F03LogUp - q11EdgeS002G025082F03LogDown) / q11EdgeS002G025082F03LogDown)) = N3.frac (21667538347171587442916456495550457353196830049554925123970589764552256840564931695056877612039440841881955016461218604424351864025692339012049418601022085426647) (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G025082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((21667538347171587442916456495550457353196830049554925123970589764552256840564931695056877612039440841881955016461218604424351864025692339012049418601022085426647 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360) * (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 : Int) = (17954431296406415535511964265071128119294909874651060030546128639865764433998884446678552097045791019706837601739244642264224246250934547199121337072137672619335893025652536123 : Int) * 265358288974913075532353580367137049146015054312755397709709154957732996025086685147442121757682923351967736365123358535573342505154669085943516680571783070351360 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) + ((q11EdgeS002G025082F03LogUp - q11EdgeS002G025082F03LogDown) / q11EdgeS002G025082F03LogDown)) + ((q11EdgeS002G025082F03LogK : Rat) * L2.hi)) = N3.frac (17954431296406415535511964265071128119294909874651060030546128639865764433998884446678552097045791019706837601739244642264224246250934547199121337072137672619335893025652536123) (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900396332930 : Int) * 5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 ≤ (17954431296402173220786261958391570088924826437606181678925005485339324456801902836030764377018503372407562652049861795199200032720392703980599779818556305487516977021417098437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1574998055304956194276836587162640055698838166580472038353229327589767057873403025806754296739052775271868949397002899214560235764218819961113563451990157253101916704695386112 rfl
  have hInt114 : (17954431296402173220786261958391570088924826437606181678925005485339324456801902836030764377018503372407562652049861795199200032720392703980599779818556305487516977021417098437 : Int) * 1099511627776 < ((3900396332930 : Int)+1) * 5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3486309641512691272999804884073341869235836178679297357660205177066700304055282832870959512420854057460669967479281862892780433966056698188138692570878629946898083295304613887 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) + ((q11EdgeS002G025082F03LogK : Rat) * L2.lo))) = N3.frac (3900396332930) 1099511627776 := root129_rdn_cert (3900396332930 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900396332932 : Int)-1) * 5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 < (17954431296406415535511964265071128119294909874651060030546128639865764433998884446678552097045791019706837601739244642264224246250934547199121337072137672619335893025652536123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1178164728082346889039002712389541688915179376165510701069796581146872213232047027635836707782316100093169793838755272927485494509967589843490288198802069537825717182370152447 rfl
  have hInt118 : (17954431296406415535511964265071128119294909874651060030546128639865764433998884446678552097045791019706837601739244642264224246250934547199121337072137672619335893025652536123 : Int) * 1099511627776 ≤ (3900396332932 : Int) * 5061307696817647467276641471235981924934674345259769396013434504656467361928685858677713809159906832732538916876284762107340669730275518149252256022868787200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3883142968735300578237638758846440236019494969094258694943637923509595148696638831041877101377590732639369123037529489179855175220307928305761967824066717662174282817629847552 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) + ((q11EdgeS002G025082F03LogUp - q11EdgeS002G025082F03LogDown) / q11EdgeS002G025082F03LogDown)) + ((q11EdgeS002G025082F03LogK : Rat) * L2.hi))) = N3.frac (3900396332932) 1099511627776 := root129_rup_cert (3900396332932 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G025082F03LogPositive.lo = N3.frac (1950198166465) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G025082F03LogPositive.hi = N3.frac (975099083233) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900396332930 : Int) * 549755813888 = (1950198166465 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) + ((q11EdgeS002G025082F03LogK : Rat) * L2.lo))) = q11EdgeS002G025082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900396332932 : Int) * 274877906944 = (975099083233 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F03LogY * q11EdgeS002G025082F03LogP6) / ((1 : Rat) - (q11EdgeS002G025082F03LogY ^ 2))))) + ((q11EdgeS002G025082F03LogUp - q11EdgeS002G025082F03LogDown) / q11EdgeS002G025082F03LogDown)) + ((q11EdgeS002G025082F03LogK : Rat) * L2.hi))) = q11EdgeS002G025082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G025082F03LogValue : QI := ⟨((1950198166465 : Rat) / 549755813888), ((975099083233 : Rat) / 274877906944)⟩
theorem q11EdgeS002G025082F03LogValue_exact : logI q11EdgeS002G025082F03LogArgument = q11EdgeS002G025082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082F03LogArgument q11EdgeS002G025082F03LogK q11EdgeS002G025082F03LogPositive q11EdgeS002G025082F03LogValue q11EdgeS002G025082F03LogK_exact q11EdgeS002G025082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F03LogArgument = N3.frac (879519046003155667465379621538472670409539001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (879519046003155667465379621538472670409539001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879519046003155667465379621538472670409539000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F03LogPositive.lo = N3.frac (1950198166465) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G025082F03LogPositive.hi = N3.frac (975099083233) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G025082F03LogValue.lo = N3.frac (1950198166465) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G025082F03LogValue.hi = N3.frac (975099083233) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1950198166465 : Int) * 549755813888 = (1950198166465 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G025082F03LogPositive.lo = q11EdgeS002G025082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (975099083233 : Int) * 274877906944 = (975099083233 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G025082F03LogPositive.hi = q11EdgeS002G025082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082F03AtanMagnitude : Rat := ((9880715634618171548167 : Rat) / 309510892550000000000)
def q11EdgeS002G025082F03AtanReduced : Rat := ((309510892550000000000 : Rat) / 9880715634618171548167)
def q11EdgeS002G025082F03AtanRatio : Rat := ((309510892550000000000 : Rat) / 9880715634618171548167)
def q11EdgeS002G025082F03AtanDown : Rat := ((17220960397 : Rat) / 549755813888)
def q11EdgeS002G025082F03AtanUp : Rat := ((34441920795 : Rat) / 1099511627776)
def q11EdgeS002G025082F03AtanIndex : Nat := 0
theorem q11EdgeS002G025082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082F03AtanArgument = q11EdgeS002G025082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082F03AtanArgument = N3.frac (9880715634618171548167) (309510892550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (0 : Int) * 309510892550000000000 ≤ (9880715634618171548167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9880715634618171548167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082F03AtanMagnitude = N3.frac (9880715634618171548167) (309510892550000000000) := rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9880715634618171548167 : Int) * 309510892550000000000 = (9880715634618171548167 : Int) * 309510892550000000000 := rfl
  have hBridge11 : q11EdgeS002G025082F03AtanArgument = q11EdgeS002G025082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082F03AtanMagnitude = q11EdgeS002G025082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G025082F03AtanMagnitude = N3.frac (9880715634618171548167) (309510892550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (1 : Int) * 309510892550000000000 < (9880715634618171548167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9571204742068171548166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 309510892550000000000 * (9880715634618171548167 : Int) = (309510892550000000000 : Int) * 1 * (9880715634618171548167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082F03AtanMagnitude) = N3.frac (309510892550000000000) (9880715634618171548167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082F03AtanReduced = N3.frac (309510892550000000000) (9880715634618171548167) := rfl
  have hInt14 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (309510892550000000000 : Int) * 9880715634618171548167 = (309510892550000000000 : Int) * 9880715634618171548167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082F03AtanMagnitude) = q11EdgeS002G025082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082F03AtanIndex_exact : atIdx q11EdgeS002G025082F03AtanReduced = q11EdgeS002G025082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G025082F03AtanReduced = N3.frac (309510892550000000000) (9880715634618171548167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9880715634618171548167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9880715634618171548166 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (309510892550000000000 : Int) * 8 < (1 : Int) * 9880715634618171548167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7404628494218171548166 rfl
  have hBridge13 : q11EdgeS002G025082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082F03AtanIndex]
theorem q11EdgeS002G025082F03AtanRatio_exact : (q11EdgeS002G025082F03AtanReduced - (q11EdgeS002G025082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082F03AtanReduced * ((q11EdgeS002G025082F03AtanIndex : Rat) / 4)) = q11EdgeS002G025082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G025082F03AtanReduced = N3.frac (309510892550000000000) (9880715634618171548167) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((309510892550000000000 : Int) * 1 - (0 : Int) * 9880715634618171548167) * (9880715634618171548167 : Int) = (309510892550000000000 : Int) * 9880715634618171548167 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082F03AtanReduced - ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (309510892550000000000) (9880715634618171548167) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309510892550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9880715634618171548167 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082F03AtanReduced * ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082F03AtanReduced * ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (309510892550000000000 : Int) * 1 * (9880715634618171548167 : Int) = (309510892550000000000 : Int) * 9880715634618171548167 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F03AtanReduced - ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F03AtanReduced * ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (309510892550000000000) (9880715634618171548167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082F03AtanRatio = N3.frac (309510892550000000000) (9880715634618171548167) := rfl
  have hInt35 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9880715634618171548167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (309510892550000000000 : Int) * 9880715634618171548167 = (309510892550000000000 : Int) * 9880715634618171548167 := rfl
  have hBridge38 : ((q11EdgeS002G025082F03AtanReduced - ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F03AtanReduced * ((q11EdgeS002G025082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082F03AtanDown_exact : rdn q11EdgeS002G025082F03AtanRatio = q11EdgeS002G025082F03AtanDown := by
  have hBridge1 : q11EdgeS002G025082F03AtanRatio = N3.frac (309510892550000000000) (9880715634618171548167) := rfl
  have hInt2 : 0 < (9880715634618171548167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34441920794 : Int) * 9880715634618171548167 ≤ (309510892550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6496622573727830115402 rfl
  have hInt4 : (309510892550000000000 : Int) * 1099511627776 < ((34441920794 : Int)+1) * 9880715634618171548167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3384093060890341432764 rfl
  have hBridge5 : (rdn q11EdgeS002G025082F03AtanRatio) = N3.frac (34441920794) 1099511627776 := root129_rdn_cert (34441920794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34441920794 : Int) * 549755813888 = (17220960397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082F03AtanRatio) = q11EdgeS002G025082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082F03AtanUp_exact : rup q11EdgeS002G025082F03AtanRatio = q11EdgeS002G025082F03AtanUp := by
  have hBridge1 : q11EdgeS002G025082F03AtanRatio = N3.frac (309510892550000000000) (9880715634618171548167) := rfl
  have hInt2 : 0 < (9880715634618171548167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34441920795 : Int)-1) * 9880715634618171548167 < (309510892550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6496622573727830115401 rfl
  have hInt4 : (309510892550000000000 : Int) * 1099511627776 ≤ (34441920795 : Int) * 9880715634618171548167 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3384093060890341432765 rfl
  have hBridge5 : (rup q11EdgeS002G025082F03AtanRatio) = N3.frac (34441920795) 1099511627776 := root129_rup_cert (34441920795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F03AtanUp = N3.frac (34441920795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34441920795 : Int) * 1099511627776 = (34441920795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082F03AtanRatio) = q11EdgeS002G025082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082F03AtanH0 : Rat := ((8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G025082F03AtanH1 : Rat := ((9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G025082F03AtanH2 : Rat := ((19118242010178780314982891528192274177175840500262931642108474311854476637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G025082F03AtanH3 : Rat := ((9036145395840803602654664473916002186183820659375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G025082F03AtanH4 : Rat := ((3321876950647274848863503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G025082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F03AtanP1 : Rat := ((296561476995042397609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G025082F03AtanP2 : Rat := ((87948709637481061225117194807467248916881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G025082F03AtanP3 : Rat := ((26082199229899503343264043937852359573684167175352478594137529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G025082F03AtanP4 : Rat := ((7734975526897954099780134734738113645136241035809960679620937977224260467646768161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G025082F03AtanP5 : Rat := ((2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G025082F03AtanP6 : Rat := ((680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G025082F03AtanH6_exact : hsum (-q11EdgeS002G025082F03AtanDown ^ 2) 6 0 = q11EdgeS002G025082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge8 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (-296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082F03AtanH5_exact : hsum (-q11EdgeS002G025082F03AtanDown ^ 2) 5 1 = q11EdgeS002G025082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge8 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (-296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-296561476995042397609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH6)) = q11EdgeS002G025082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F03AtanDown ^ 2) 5 0 q11EdgeS002G025082F03AtanH6 q11EdgeS002G025082F03AtanH5 q11EdgeS002G025082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4cf68d046bfbd7f1 : q11EdgeS002G025082F03AtanH4 = N3.frac (3321876950647274848863503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanH4_exact : hsum (-q11EdgeS002G025082F03AtanDown ^ 2) 4 2 = q11EdgeS002G025082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge8 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (-296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F03AtanH4 = N3.frac (3321876950647274848863503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4cf68d046bfbd7f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-296561476995042397609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-296561476995042397609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH5) = N3.frac (-296561476995042397609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-296561476995042397609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321876950647274848863503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH5)) = N3.frac (3321876950647274848863503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321876950647274848863503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321876950647274848863503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH5)) = q11EdgeS002G025082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F03AtanDown ^ 2) 4 1 q11EdgeS002G025082F03AtanH5 q11EdgeS002G025082F03AtanH4 q11EdgeS002G025082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec8ef61892efac49 : q11EdgeS002G025082F03AtanH3 = N3.frac (9036145395840803602654664473916002186183820659375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanH3_exact : hsum (-q11EdgeS002G025082F03AtanDown ^ 2) 3 3 = q11EdgeS002G025082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge8 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (-296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F03AtanH3 = N3.frac (9036145395840803602654664473916002186183820659375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec8ef61892efac49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F03AtanH4 = N3.frac (3321876950647274848863503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4cf68d046bfbd7f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-296561476995042397609 : Int) * (3321876950647274848863503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-985140734879743390090775502285571133894564327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH4) = N3.frac (-985140734879743390090775502285571133894564327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-985140734879743390090775502285571133894564327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036145395840803602654664473916002186183820659375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH4)) = N3.frac (9036145395840803602654664473916002186183820659375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036145395840803602654664473916002186183820659375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036145395840803602654664473916002186183820659375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH4)) = q11EdgeS002G025082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F03AtanDown ^ 2) 3 2 q11EdgeS002G025082F03AtanH4 q11EdgeS002G025082F03AtanH3 q11EdgeS002G025082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac0326f7e875afee : q11EdgeS002G025082F03AtanH2 = N3.frac (19118242010178780314982891528192274177175840500262931642108474311854476637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanH2_exact : hsum (-q11EdgeS002G025082F03AtanDown ^ 2) 2 4 = q11EdgeS002G025082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge8 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (-296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F03AtanH2 = N3.frac (19118242010178780314982891528192274177175840500262931642108474311854476637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac0326f7e875afee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F03AtanH3 = N3.frac (9036145395840803602654664473916002186183820659375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec8ef61892efac49
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-296561476995042397609 : Int) * (9036145395840803602654664473916002186183820659375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2679772624932500757250344407928075403726714118675977760408567303434375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH3) = N3.frac (-2679772624932500757250344407928075403726714118675977760408567303434375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2679772624932500757250344407928075403726714118675977760408567303434375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118242010178780314982891528192274177175840500262931642108474311854476637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH3)) = N3.frac (19118242010178780314982891528192274177175840500262931642108474311854476637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118242010178780314982891528192274177175840500262931642108474311854476637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118242010178780314982891528192274177175840500262931642108474311854476637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH3)) = q11EdgeS002G025082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F03AtanDown ^ 2) 2 3 q11EdgeS002G025082F03AtanH3 q11EdgeS002G025082F03AtanH2 q11EdgeS002G025082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a19f1cac1d5e1f70 : q11EdgeS002G025082F03AtanH1 = N3.frac (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanH1_exact : hsum (-q11EdgeS002G025082F03AtanDown ^ 2) 1 5 = q11EdgeS002G025082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge8 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (-296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F03AtanH1 = N3.frac (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a19f1cac1d5e1f70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F03AtanH2 = N3.frac (19118242010178780314982891528192274177175840500262931642108474311854476637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac0326f7e875afee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-296561476995042397609 : Int) * (19118242010178780314982891528192274177175840500262931642108474311854476637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5669734088087287481968472573704465053807967285105899391642186390102535672000901015980355160933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH2) = N3.frac (-5669734088087287481968472573704465053807967285105899391642186390102535672000901015980355160933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5669734088087287481968472573704465053807967285105899391642186390102535672000901015980355160933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH2)) = N3.frac (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH2)) = q11EdgeS002G025082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F03AtanDown ^ 2) 1 4 q11EdgeS002G025082F03AtanH2 q11EdgeS002G025082F03AtanH1 q11EdgeS002G025082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d39c6ee113d35587 : q11EdgeS002G025082F03AtanH0 = N3.frac (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanH0_exact : hsum (-q11EdgeS002G025082F03AtanDown ^ 2) 0 6 = q11EdgeS002G025082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge8 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (-296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F03AtanH0 = N3.frac (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d39c6ee113d35587
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F03AtanH1 = N3.frac (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a19f1cac1d5e1f70
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-296561476995042397609 : Int) * (9631303025633206248323695865808454489501362826941198590017861942651552867752373455532930623009947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2856273450668604334340179302477263368127516344345410605257412388748555433704632298851407654259285078975847767136016723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH1) = N3.frac (-2856273450668604334340179302477263368127516344345410605257412388748555433704632298851407654259285078975847767136016723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2856273450668604334340179302477263368127516344345410605257412388748555433704632298851407654259285078975847767136016723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH1)) = N3.frac (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F03AtanDown ^ 2)) * q11EdgeS002G025082F03AtanH1)) = q11EdgeS002G025082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F03AtanDown ^ 2) 0 5 q11EdgeS002G025082F03AtanH1 q11EdgeS002G025082F03AtanH0 q11EdgeS002G025082F03AtanH1_exact hBridge33
theorem q11EdgeS002G025082F03AtanP0_exact : (q11EdgeS002G025082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43ebf7d583b89190 : q11EdgeS002G025082F03AtanP1 = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanP1_exact : (q11EdgeS002G025082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G025082F03AtanP1 = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43ebf7d583b89190
  have hBridge2 : q11EdgeS002G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge10 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (296561476995042397609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03AtanP0 * (q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296561476995042397609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (296561476995042397609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F03AtanP0 * (q11EdgeS002G025082F03AtanDown ^ 2)) = q11EdgeS002G025082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03AtanDown ^ 2) 0 q11EdgeS002G025082F03AtanP0 q11EdgeS002G025082F03AtanP1 q11EdgeS002G025082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2b59cbd6e2bd69a : q11EdgeS002G025082F03AtanP2 = N3.frac (87948709637481061225117194807467248916881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanP2_exact : (q11EdgeS002G025082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G025082F03AtanP2 = N3.frac (87948709637481061225117194807467248916881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e2b59cbd6e2bd69a
  have hBridge2 : q11EdgeS002G025082F03AtanP1 = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43ebf7d583b89190
  have hBridge3 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge10 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296561476995042397609 : Int) * (296561476995042397609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (87948709637481061225117194807467248916881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03AtanP1 * (q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (87948709637481061225117194807467248916881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87948709637481061225117194807467248916881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (87948709637481061225117194807467248916881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F03AtanP1 * (q11EdgeS002G025082F03AtanDown ^ 2)) = q11EdgeS002G025082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03AtanDown ^ 2) 1 q11EdgeS002G025082F03AtanP1 q11EdgeS002G025082F03AtanP2 q11EdgeS002G025082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d47fb5869d99863c : q11EdgeS002G025082F03AtanP3 = N3.frac (26082199229899503343264043937852359573684167175352478594137529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanP3_exact : (q11EdgeS002G025082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G025082F03AtanP3 = N3.frac (26082199229899503343264043937852359573684167175352478594137529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d47fb5869d99863c
  have hBridge2 : q11EdgeS002G025082F03AtanP2 = N3.frac (87948709637481061225117194807467248916881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e2b59cbd6e2bd69a
  have hBridge3 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge10 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87948709637481061225117194807467248916881 : Int) * (296561476995042397609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26082199229899503343264043937852359573684167175352478594137529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03AtanP2 * (q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (26082199229899503343264043937852359573684167175352478594137529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26082199229899503343264043937852359573684167175352478594137529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26082199229899503343264043937852359573684167175352478594137529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F03AtanP2 * (q11EdgeS002G025082F03AtanDown ^ 2)) = q11EdgeS002G025082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03AtanDown ^ 2) 2 q11EdgeS002G025082F03AtanP2 q11EdgeS002G025082F03AtanP3 q11EdgeS002G025082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_564a84b674961749 : q11EdgeS002G025082F03AtanP4 = N3.frac (7734975526897954099780134734738113645136241035809960679620937977224260467646768161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanP4_exact : (q11EdgeS002G025082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G025082F03AtanP4 = N3.frac (7734975526897954099780134734738113645136241035809960679620937977224260467646768161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_564a84b674961749
  have hBridge2 : q11EdgeS002G025082F03AtanP3 = N3.frac (26082199229899503343264043937852359573684167175352478594137529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d47fb5869d99863c
  have hBridge3 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge10 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26082199229899503343264043937852359573684167175352478594137529 : Int) * (296561476995042397609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7734975526897954099780134734738113645136241035809960679620937977224260467646768161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03AtanP3 * (q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (7734975526897954099780134734738113645136241035809960679620937977224260467646768161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7734975526897954099780134734738113645136241035809960679620937977224260467646768161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7734975526897954099780134734738113645136241035809960679620937977224260467646768161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F03AtanP3 * (q11EdgeS002G025082F03AtanDown ^ 2)) = q11EdgeS002G025082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03AtanDown ^ 2) 3 q11EdgeS002G025082F03AtanP3 q11EdgeS002G025082F03AtanP4 q11EdgeS002G025082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_612c334c99b6080b : q11EdgeS002G025082F03AtanP5 = N3.frac (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanP5_exact : (q11EdgeS002G025082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G025082F03AtanP5 = N3.frac (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_612c334c99b6080b
  have hBridge2 : q11EdgeS002G025082F03AtanP4 = N3.frac (7734975526897954099780134734738113645136241035809960679620937977224260467646768161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_564a84b674961749
  have hBridge3 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge10 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7734975526897954099780134734738113645136241035809960679620937977224260467646768161 : Int) * (296561476995042397609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03AtanP4 * (q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F03AtanP4 * (q11EdgeS002G025082F03AtanDown ^ 2)) = q11EdgeS002G025082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03AtanDown ^ 2) 4 q11EdgeS002G025082F03AtanP4 q11EdgeS002G025082F03AtanP5 q11EdgeS002G025082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5840a18f4c829448 : q11EdgeS002G025082F03AtanP6 = N3.frac (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanP6_exact : (q11EdgeS002G025082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G025082F03AtanP6 = N3.frac (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5840a18f4c829448
  have hBridge2 : q11EdgeS002G025082F03AtanP5 = N3.frac (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_612c334c99b6080b
  have hBridge3 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220960397 : Int) * (17220960397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296561476995042397609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F03AtanDown ^ 2) = (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanDown) := pow_two q11EdgeS002G025082F03AtanDown
  have hBridge10 : (q11EdgeS002G025082F03AtanDown ^ 2) = N3.frac (296561476995042397609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2293895766777363562942526350134859942260217684841854676380425388964114297428486582865121401021603727049 : Int) * (296561476995042397609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F03AtanP5 * (q11EdgeS002G025082F03AtanDown ^ 2)) = N3.frac (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F03AtanP5 * (q11EdgeS002G025082F03AtanDown ^ 2)) = q11EdgeS002G025082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F03AtanDown ^ 2) 5 q11EdgeS002G025082F03AtanP5 q11EdgeS002G025082F03AtanP6 q11EdgeS002G025082F03AtanP5_exact hBridge19
def q11EdgeS002G025082F03AtanSeries : QI := ⟨((591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Rat) / (45045 * 2 ^ 507)), ((591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G025082F03AtanShifted : QI := ⟨((591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Rat) / (45045 * 2 ^ 507)), ((591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G025082F03AtanPositive : QI := ⟨((554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471 : Rat) / (859165191650390625 * 2 ^ 507)), ((554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G025082F03AtanValue : QI := ⟨((1692678164015 : Rat) / 1099511627776), ((1692678164017 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc5f0bda981100b6 : q11EdgeS002G025082F03AtanSeries.lo = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acb3097eabada50c : q11EdgeS002G025082F03AtanSeries.hi = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanSeries_exact : atser q11EdgeS002G025082F03AtanRatio = q11EdgeS002G025082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082F03AtanRatio q11EdgeS002G025082F03AtanDown q11EdgeS002G025082F03AtanUp q11EdgeS002G025082F03AtanH0 q11EdgeS002G025082F03AtanP6 q11EdgeS002G025082F03AtanSeries
    q11EdgeS002G025082F03AtanDown_exact q11EdgeS002G025082F03AtanUp_exact q11EdgeS002G025082F03AtanH0_exact q11EdgeS002G025082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F03AtanDown = N3.frac (17220960397) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082F03AtanUp = N3.frac (34441920795) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082F03AtanH0 = N3.frac (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d39c6ee113d35587
  have hBridge7 : q11EdgeS002G025082F03AtanP6 = N3.frac (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5840a18f4c829448
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17220960397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17220960397 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17220960397 : Int) * (8734932620661771105780659753305370534046355464274072042478956132936782704613516792888376277029019607426301975363303499437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (150423928730879784144527639380203575814223027612448342997455005271204602260743921881225179108351047479224833413894319250896088796489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanH0) = N3.frac (150423928730879784144527639380203575814223027612448342997455005271204602260743921881225179108351047479224833413894319250896088796489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17220960397 : Int) * (680281116668170245254137844543093066035815790136021557108183504038999107908283684835034544236552564714146318893127366225841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11715094168969496383975285021255548250088089505519690478098301967664293180806882844785359364424616316751093383321879249252123219018877 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanP6) = N3.frac (11715094168969496383975285021255548250088089505519690478098301967664293180806882844785359364424616316751093383321879249252123219018877) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11715094168969496383975285021255548250088089505519690478098301967664293180806882844785359364424616316751093383321879249252123219018877 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11715094168969496383975285021255548250088089505519690478098301967664293180806882844785359364424616316751093383321879249252123219018877 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanP6) / (13 : Rat)) = N3.frac (11715094168969496383975285021255548250088089505519690478098301967664293180806882844785359364424616316751093383321879249252123219018877) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((150423928730879784144527639380203575814223027612448342997455005271204602260743921881225179108351047479224833413894319250896088796489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11715094168969496383975285021255548250088089505519690478098301967664293180806882844785359364424616316751093383321879249252123219018877 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanH0) - ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanP6) / (13 : Rat))) = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((150423928730879784144527639380203575814223027612448342997455005271204602260743921881225179108351047479224833413894319250896088796489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11715094168969496383975285021255548250088089505519690478098301967664293180806882844785359364424616316751093383321879249252123219018877 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591016956824552078671102400946387417570302025059891320679136656661520854380562661117419018843445471046235795575512617332028115585257513685951181813015511013 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanH0) + ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanP6) / (13 : Rat))) = N3.frac (591016956824552078671102400946387417570302025059891320679136656661520854380562661117419018843445471046235795575512617332028115585257513685951181813015511013) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34441920795 : Int) * 549755813888 - (17220960397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G025082F03AtanUp - q11EdgeS002G025082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((591016956824552078671102400946387417570302025059891320679136656661520854380562661117419018843445471046235795575512617332028115585257513685951181813015511013 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanH0) + ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F03AtanUp - q11EdgeS002G025082F03AtanDown)) = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082F03AtanSeries.lo = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc5f0bda981100b6
  have hBridge52 : q11EdgeS002G025082F03AtanSeries.hi = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb3097eabada50c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanH0) - ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanP6) / (13 : Rat))) = q11EdgeS002G025082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanH0) + ((q11EdgeS002G025082F03AtanDown * q11EdgeS002G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F03AtanUp - q11EdgeS002G025082F03AtanDown)) = q11EdgeS002G025082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e2301f77aac855c : q11EdgeS002G025082F03AtanShifted.lo = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2be6caecad9e695 : q11EdgeS002G025082F03AtanShifted.hi = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanShifted_exact : atanS q11EdgeS002G025082F03AtanReduced = q11EdgeS002G025082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082F03AtanReduced q11EdgeS002G025082F03AtanRatio q11EdgeS002G025082F03AtanIndex q11EdgeS002G025082F03AtanSeries q11EdgeS002G025082F03AtanShifted
    q11EdgeS002G025082F03AtanIndex_exact q11EdgeS002G025082F03AtanRatio_exact q11EdgeS002G025082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F03AtanSeries.lo = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc5f0bda981100b6
  have hBridge5 : q11EdgeS002G025082F03AtanSeries.hi = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb3097eabada50c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082F03AtanSeries.lo) = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082F03AtanSeries.hi) = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082F03AtanShifted.lo = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e2301f77aac855c
  have hBridge17 : q11EdgeS002G025082F03AtanShifted.hi = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2be6caecad9e695
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082F03AtanSeries.lo) = q11EdgeS002G025082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082F03AtanSeries.hi) = q11EdgeS002G025082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bb4d9cd6ffc140e6 : q11EdgeS002G025082F03AtanPositive.lo = N3.frac (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b40279f25b8caf5 : q11EdgeS002G025082F03AtanPositive.hi = N3.frac (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F03AtanPositive_exact : atanP q11EdgeS002G025082F03AtanMagnitude = q11EdgeS002G025082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082F03AtanMagnitude q11EdgeS002G025082F03AtanReduced q11EdgeS002G025082F03AtanShifted q11EdgeS002G025082F03AtanPositive
    q11EdgeS002G025082F03AtanReduced_exact q11EdgeS002G025082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F03AtanMagnitude = N3.frac (9880715634618171548167) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (1 : Int) * 309510892550000000000 < (9880715634618171548167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9571204742068171548166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082F03AtanShifted.lo = N3.frac (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e2301f77aac855c
  have hBridge24 : q11EdgeS002G025082F03AtanShifted.hi = N3.frac (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2be6caecad9e695
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (591016956841717503896808439772386446771477949894174231242655165632523140177233177471805779385232481350495438622496797521525645044281616965305862087871692773 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F03AtanShifted.hi) = N3.frac (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (591016956824552078589916798355428807629353299862590371306026196388269399367341428481505467100453772931873255180050026256943038438836890488633967905214693403 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F03AtanShifted.lo) = N3.frac (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082F03AtanPositive.lo = N3.frac (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb4d9cd6ffc140e6
  have hBridge46 : q11EdgeS002G025082F03AtanPositive.hi = N3.frac (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b40279f25b8caf5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F03AtanShifted.hi) = q11EdgeS002G025082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F03AtanShifted.lo) = q11EdgeS002G025082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082F03AtanValue_exact : atanI q11EdgeS002G025082F03AtanArgument = q11EdgeS002G025082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082F03AtanArgument q11EdgeS002G025082F03AtanMagnitude q11EdgeS002G025082F03AtanPositive q11EdgeS002G025082F03AtanValue
    q11EdgeS002G025082F03AtanMagnitude_exact q11EdgeS002G025082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F03AtanArgument = N3.frac (9880715634618171548167) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (0 : Int) * 309510892550000000000 ≤ (9880715634618171548167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9880715634618171548167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F03AtanPositive.lo = N3.frac (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb4d9cd6ffc140e6
  have hBridge10 : q11EdgeS002G025082F03AtanPositive.hi = N3.frac (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b40279f25b8caf5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692678164015 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59848196164128236665297711075025122843331591610044846322285953496320841282518666298506911133380488643576347896524323461101854704578726038320066449337425742201263275114496 rfl
  have hInt13 : (554190453635935183839198902204424354135478898085378489739488720178764854758819292790741154359257189341591852162451842562171320929416188529124965020079716410268033929007471 : Int) * 1099511627776 < ((1692678164015 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 300136862265270470694917449798019808337329152930994834933267903134270825853830370138790211202606700709113326631126905539411307700473538439431846454137774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G025082F03AtanPositive.lo) = N3.frac (1692678164015) 1099511627776 := root129_rdn_cert (1692678164015 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692678164017 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59848199845752512957371232136532349858609085227389289959697537198701267652914308203035635927005265484837396624787319557232116101386447526505380785243967210190240871350271 rfl
  have hInt17 : (554190453636262588345906276101478529204989565755885679497332731475251138004152919713021849974540579200342023829171122748447834766178069980765712407549332731626825231806097 : Int) * 1099511627776 ≤ (1692678164017 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 300136858583646194402843928736512581322051659313650391295856319431890399483434728234261486408981923867852277902863909443281046303665816951246532118231232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G025082F03AtanPositive.hi) = N3.frac (1692678164017) 1099511627776 := root129_rup_cert (1692678164017 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082F03AtanValue.lo = N3.frac (1692678164015) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082F03AtanValue.hi = N3.frac (1692678164017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692678164015 : Int) * 1099511627776 = (1692678164015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082F03AtanPositive.lo) = q11EdgeS002G025082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692678164017 : Int) * 1099511627776 = (1692678164017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082F03AtanPositive.hi) = q11EdgeS002G025082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082F03 : EV := ⟨⟨((665321685345 : Rat) / 137438953472), ((332660842673 : Rat) / 68719476736)⟩, ⟨((1950198166465 : Rat) / 1099511627776), ((975099083233 : Rat) / 549755813888)⟩, ⟨((1692678164015 : Rat) / 1099511627776), ((1692678164017 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082F03AtU_exact : edge q11EdgeS002G025082F03U q11EdgeS002G025082Y = q11EdgeS002G025082F03 := by
  refine q11Edge082_exact q11EdgeS002G025082F03U q11EdgeS002G025082Y q11EdgeS002G025082F03LogArgument q11EdgeS002G025082F03AtanArgument q11EdgeS002G025082F03LogValue q11EdgeS002G025082F03AtanValue q11EdgeS002G025082F03
    q11EdgeS002G025082F03LogArgument_exact q11EdgeS002G025082F03AtanArgument_exact q11EdgeS002G025082F03LogValue_exact q11EdgeS002G025082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F03U = N3.frac (29642146903854514644501) (5032881635875131245000) := rfl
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
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (29642146903854514644501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29642146903854514644501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082F03LogValue.lo = N3.frac (1950198166465) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G025082F03LogValue.hi = N3.frac (975099083233) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1950198166465 : Int) * (1099511627776 : Int) = (1950198166465 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.lo) = N3.frac (1950198166465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (975099083233 : Int) * (549755813888 : Int) = (975099083233 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.hi) = N3.frac (975099083233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082F03AtanValue.lo = N3.frac (1692678164015) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082F03AtanValue.hi = N3.frac (1692678164017) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1950198166465 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850686538689 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.lo) - (1 : Rat)) = N3.frac (850686538689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29642146903854514644501 : Int) * (850686538689 : Int) * (5533711879865003273467587461120000 : Int) = (25216175348950855135356617017599189 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.lo) - (1 : Rat))) = N3.frac (25216175348950855135356617017599189) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1692678164015 : Int) * (37757313590781954649751552 : Int) = (10723983269872637996484375 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.lo) = N3.frac (10723983269872637996484375) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25216175348950855135356617017599189 : Int) * 37757313590781954649751552 + (10723983269872637996484375 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (26787882336983388960121367017599189 : Int) * 5533711879865003273467587461120000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.lo)) = N3.frac (26787882336983388960121367017599189) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((975099083233 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425343269345 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.hi) - (1 : Rat)) = N3.frac (425343269345) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (553371187986500327346758746112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29642146903854514644501 : Int) * (425343269345 : Int) * (553371187986500327346758746112000 : Int) = (2521617534898049728226047153224369 : Int) * 5032881635875131245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.hi) - (1 : Rat))) = N3.frac (2521617534898049728226047153224369) (553371187986500327346758746112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1692678164017 : Int) * (37757313590781954649751552 : Int) = (10723983269885309021015625 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.hi) = N3.frac (10723983269885309021015625) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (553371187986500327346758746112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (553371187986500327346758746112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2521617534898049728226047153224369 : Int) * 37757313590781954649751552 + (10723983269885309021015625 : Int) * 553371187986500327346758746112000) * (553371187986500327346758746112000 : Int) = (2678788233701488817238052153224369 : Int) * 553371187986500327346758746112000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.hi)) = N3.frac (2678788233701488817238052153224369) (553371187986500327346758746112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5322573482760 : Int) * 5533711879865003273467587461120000 ≤ (26787882336983388960121367017599189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5107769116814505130418246636273664 rfl
  have hInt80 : (26787882336983388960121367017599189 : Int) * 1099511627776 < ((5322573482760 : Int)+1) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425942763050498143049340824846335 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.lo))) = N3.frac (5322573482760) 1099511627776 := root129_rdn_cert (5322573482760 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (553371187986500327346758746112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5322573482768 : Int)-1) * 553371187986500327346758746112000 < (2678788233701488817238052153224369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100553610248419697041965888569343 rfl
  have hInt84 : (2678788233701488817238052153224369 : Int) * 1099511627776 ≤ (5322573482768 : Int) * 553371187986500327346758746112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452817577738080630304792857542656 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.hi))) = N3.frac (5322573482768) 1099511627776 := root129_rup_cert (5322573482768 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082F03.g.lo = N3.frac (665321685345) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5322573482760 : Int) * 137438953472 = (665321685345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.lo))) = q11EdgeS002G025082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082F03.g.hi = N3.frac (332660842673) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5322573482768 : Int) * 68719476736 = (332660842673 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F03AtanValue.hi))) = q11EdgeS002G025082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082F03.l.lo = N3.frac (1950198166465) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1950198166465 : Int) * 1099511627776 = (1950198166465 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.lo) = q11EdgeS002G025082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082F03.l.hi = N3.frac (975099083233) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (975099083233 : Int) * 549755813888 = (975099083233 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F03LogValue.hi) = q11EdgeS002G025082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082F03.a.lo = N3.frac (1692678164015) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692678164015 : Int) * 1099511627776 = (1692678164015 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082F03AtanValue.lo = q11EdgeS002G025082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082F03.a.hi = N3.frac (1692678164017) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692678164017 : Int) * 1099511627776 = (1692678164017 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082F03AtanValue.hi = q11EdgeS002G025082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082F03_exact : edge (q11EdgeS002G025082X + frequencyEdge 3) q11EdgeS002G025082Y = q11EdgeS002G025082F03 := by
  rw [q11EdgeS002G025082F03U_exact]
  exact q11EdgeS002G025082F03AtU_exact

end Li2Lean.P0.Q11Data
end
