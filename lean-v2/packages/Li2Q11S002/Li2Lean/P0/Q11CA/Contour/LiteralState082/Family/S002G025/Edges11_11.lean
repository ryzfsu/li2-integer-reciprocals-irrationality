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
def q11EdgeS002G025082F02U : Rat := ((24609265267979383399501 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082F02LogArgument : Rat := ((606478109963240271852314380706752135367049001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082F02AtanArgument : Rat := ((24609265267979383399501 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082F02U_exact : q11EdgeS002G025082X + frequencyEdge 2 = q11EdgeS002G025082F02U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 2 + (5 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (24609265267979383399501 : Int) * 5032881635875131245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G025082X + frequencyEdge 2) = N3.frac (24609265267979383399501) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082F02U = N3.frac (24609265267979383399501) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24609265267979383399501 : Int) * 5032881635875131245000 = (24609265267979383399501 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X + frequencyEdge 2) = q11EdgeS002G025082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082F02LogArgument_exact : q11EdgeS002G025082F02U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082F02LogArgument := by
  have hBridge1 : q11EdgeS002G025082F02U = N3.frac (24609265267979383399501) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24609265267979383399501 : Int) * (24609265267979383399501 : Int) * (25329897560729137168116225845975250025000000 : Int) = (605615937029776393042791880706752135367049001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082F02U * q11EdgeS002G025082F02U) = N3.frac (605615937029776393042791880706752135367049001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02U ^ 2) = (q11EdgeS002G025082F02U * q11EdgeS002G025082F02U) := pow_two q11EdgeS002G025082F02U
  have hBridge8 : (q11EdgeS002G025082F02U ^ 2) = N3.frac (605615937029776393042791880706752135367049001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((605615937029776393042791880706752135367049001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (606478109963240271852314380706752135367049001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082F02U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (606478109963240271852314380706752135367049001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082F02LogArgument = N3.frac (606478109963240271852314380706752135367049001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606478109963240271852314380706752135367049001 : Int) * 25329897560729137168116225845975250025000000 = (606478109963240271852314380706752135367049001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082F02U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082F02AtanArgument_exact : q11EdgeS002G025082F02U / q11EdgeS002G025082Y = q11EdgeS002G025082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G025082F02U = N3.frac (24609265267979383399501) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24609265267979383399501 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (24609265267979383399501 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082F02U / q11EdgeS002G025082Y) = N3.frac (24609265267979383399501) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082F02AtanArgument = N3.frac (24609265267979383399501) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24609265267979383399501 : Int) * 928532677650000000000 = (24609265267979383399501 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082F02U / q11EdgeS002G025082Y) = q11EdgeS002G025082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082F02LogK : Int := 5
def q11EdgeS002G025082F02LogDown : Rat := ((822681147221 : Rat) / 1099511627776)
def q11EdgeS002G025082F02LogUp : Rat := ((411340573611 : Rat) / 549755813888)
def q11EdgeS002G025082F02LogY : Rat := ((-276830480555 : Rat) / 1922192774997)
theorem q11EdgeS002G025082F02LogK_exact : logRed q11EdgeS002G025082F02LogArgument = q11EdgeS002G025082F02LogK := by
  have hBridge1 : q11EdgeS002G025082F02LogArgument = N3.frac (606478109963240271852314380706752135367049001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-925863570417071890725064973713485166048999 : Int) * 606478109963240271852314380706752135367049001 + (22168111297099125930181401809907892591898768 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082F02LogArgument.num = (606478109963240271852314380706752135367049001 : Int) ∧ q11EdgeS002G025082F02LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (-925863570417071890725064973713485166048999) (22168111297099125930181401809907892591898768) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 606478109963240271852314380706752135367049001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (606478109963240271852314380706752135367049001 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 606478109963240271852314380706752135367049001 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405278360971666194689859613535604000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (606478109963240271852314380706752135367049001 : Int) * 1 * (405278360971666194689859613535604000400000000 : Int) = (606478109963240271852314380706752135367049001 : Int) * 25329897560729137168116225845975250025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082F02LogArgument / pow2z (4 : Int)) = N3.frac (606478109963240271852314380706752135367049001) (405278360971666194689859613535604000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (405278360971666194689859613535604000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405278360971666194689859613535604000399999999 rfl
  have hInt41 : (4 : Int) * 405278360971666194689859613535604000400000000 < (606478109963240271852314380706752135367049001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198320886003056036797504687977840404501147002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G025082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G025082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 606478109963240271852314380706752135367049001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G025082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G025082F02LogDown_exact : rdn (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK) = q11EdgeS002G025082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogArgument = N3.frac (606478109963240271852314380706752135367049001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810556721943332389379719227071208000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606478109963240271852314380706752135367049001 : Int) * 1 * (810556721943332389379719227071208000800000000 : Int) = (606478109963240271852314380706752135367049001 : Int) * 25329897560729137168116225845975250025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK) = N3.frac (606478109963240271852314380706752135367049001) (810556721943332389379719227071208000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810556721943332389379719227071208000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822681147221 : Int) * 810556721943332389379719227071208000800000000 ≤ (606478109963240271852314380706752135367049001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160440181100449085961611715130060546264651776 rfl
  have hInt18 : (606478109963240271852314380706752135367049001 : Int) * 1099511627776 < ((822681147221 : Int)+1) * 810556721943332389379719227071208000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650116540842883303418107511941147454535348223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK)) = N3.frac (822681147221) 1099511627776 := root129_rdn_cert (822681147221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F02LogDown = N3.frac (822681147221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822681147221 : Int) * 1099511627776 = (822681147221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK)) = q11EdgeS002G025082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F02LogUp_exact : rup (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK) = q11EdgeS002G025082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogArgument = N3.frac (606478109963240271852314380706752135367049001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810556721943332389379719227071208000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606478109963240271852314380706752135367049001 : Int) * 1 * (810556721943332389379719227071208000800000000 : Int) = (606478109963240271852314380706752135367049001 : Int) * 25329897560729137168116225845975250025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK) = N3.frac (606478109963240271852314380706752135367049001) (810556721943332389379719227071208000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810556721943332389379719227071208000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822681147222 : Int)-1) * 810556721943332389379719227071208000800000000 < (606478109963240271852314380706752135367049001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160440181100449085961611715130060546264651775 rfl
  have hInt18 : (606478109963240271852314380706752135367049001 : Int) * 1099511627776 ≤ (822681147222 : Int) * 810556721943332389379719227071208000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650116540842883303418107511941147454535348224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK)) = N3.frac (822681147222) 1099511627776 := root129_rup_cert (822681147222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F02LogUp = N3.frac (411340573611) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822681147222 : Int) * 549755813888 = (411340573611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082F02LogArgument / pow2z q11EdgeS002G025082F02LogK)) = q11EdgeS002G025082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F02LogY_exact : logCoordinate q11EdgeS002G025082F02LogDown = q11EdgeS002G025082F02LogY := by
  have hBridge1 : q11EdgeS002G025082F02LogDown = N3.frac (822681147221) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((822681147221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276830480555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082F02LogDown - (1 : Rat)) = N3.frac (-276830480555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((822681147221 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922192774997 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082F02LogDown + (1 : Rat)) = N3.frac (1922192774997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276830480555 : Int) * 1099511627776 * (1922192774997 : Int) = (-276830480555 : Int) * 1099511627776 * (1922192774997 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082F02LogDown - (1 : Rat)) / (q11EdgeS002G025082F02LogDown + (1 : Rat))) = N3.frac (-276830480555) (1922192774997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082F02LogDown = ((q11EdgeS002G025082F02LogDown - (1 : Rat)) / (q11EdgeS002G025082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082F02LogDown = N3.frac (-276830480555) (1922192774997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt23 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276830480555 : Int) * 1922192774997 = (-276830480555 : Int) * 1922192774997 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082F02LogDown = q11EdgeS002G025082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082F02LogH0 : Rat := ((17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916 : Rat) / 17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591)
def q11EdgeS002G025082F02LogH1 : Rat := ((1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413 : Rat) / 4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399)
def q11EdgeS002G025082F02LogH2 : Rat := ((1314141278495285225246816090479502368567499348610559318868951058596368898336 : Rat) / 6473231188494127544087171000903806560114134042194202238729984908462994843555)
def q11EdgeS002G025082F02LogH3 : Rat := ((50877566519051351587835871754475160363158960724397 : Rat) / 350394461222317023964783462807063972269247877702079)
def q11EdgeS002G025082F02LogH4 : Rat := ((1530844138571709342586012 : Rat) / 13547691902252447383950033)
def q11EdgeS002G025082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F02LogP1 : Rat := ((76635114964312233108025 : Rat) / 3694825064250667468350009)
def q11EdgeS002G025082F02LogP2 : Rat := ((5872940845593352761554223301485946951319400625 : Rat) / 13651732255414948985640914135340154763736930300081)
def q11EdgeS002G025082F02LogP3 : Rat := ((450073496880651688249381366187123468515755412197919182331623877515625 : Rat) / 50440762507746448395484449357691999169720525004110666795298583702309050729)
def q11EdgeS002G025082F02LogP4 : Rat := ((34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625 : Rat) / 186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561)
def q11EdgeS002G025082F02LogP5 : Rat := ((2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625 : Rat) / 688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049)
def q11EdgeS002G025082F02LogP6 : Rat := ((202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625 : Rat) / 2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441)
theorem q11EdgeS002G025082F02LogH6_exact : hsum (q11EdgeS002G025082F02LogY ^ 2) 6 0 = q11EdgeS002G025082F02LogH6 := by
  have hBridge1 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt2 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge6 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge8 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082F02LogH5_exact : hsum (q11EdgeS002G025082F02LogY ^ 2) 5 1 = q11EdgeS002G025082F02LogH5 := by
  have hBridge1 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt2 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge6 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge8 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76635114964312233108025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3694825064250667468350009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH6)) = q11EdgeS002G025082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 5 0 q11EdgeS002G025082F02LogH6 q11EdgeS002G025082F02LogH5 q11EdgeS002G025082F02LogH6_exact hBridge32
theorem q11EdgeS002G025082F02LogH4_exact : hsum (q11EdgeS002G025082F02LogY ^ 2) 4 2 = q11EdgeS002G025082F02LogH4 := by
  have hBridge1 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt2 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge6 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge8 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogH4 = N3.frac (1530844138571709342586012) (13547691902252447383950033) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40643075706757342151850099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76635114964312233108025 : Int) * (1 : Int) * (40643075706757342151850099 : Int) = (76635114964312233108025 : Int) * 3694825064250667468350009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH5) = N3.frac (76635114964312233108025) (40643075706757342151850099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40643075706757342151850099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13547691902252447383950033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40643075706757342151850099 + (76635114964312233108025 : Int) * 9) * (13547691902252447383950033 : Int) = (1530844138571709342586012 : Int) * 9 * 40643075706757342151850099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH5)) = N3.frac (1530844138571709342586012) (13547691902252447383950033) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13547691902252447383950033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13547691902252447383950033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1530844138571709342586012 : Int) * 13547691902252447383950033 = (1530844138571709342586012 : Int) * 13547691902252447383950033 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH5)) = q11EdgeS002G025082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 4 1 q11EdgeS002G025082F02LogH5 q11EdgeS002G025082F02LogH4 q11EdgeS002G025082F02LogH5_exact hBridge32
theorem q11EdgeS002G025082F02LogH3_exact : hsum (q11EdgeS002G025082F02LogY ^ 2) 3 3 = q11EdgeS002G025082F02LogH3 := by
  have hBridge1 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt2 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge6 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge8 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogH3 = N3.frac (50877566519051351587835871754475160363158960724397) (350394461222317023964783462807063972269247877702079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F02LogH4 = N3.frac (1530844138571709342586012) (13547691902252447383950033) := rfl
  have hInt19 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13547691902252447383950033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50056351603188146280683351829580567467035411100297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76635114964312233108025 : Int) * (1530844138571709342586012 : Int) * (50056351603188146280683351829580567467035411100297 : Int) = (117316416551886472450359989270656128017649946300 : Int) * 3694825064250667468350009 * 13547691902252447383950033 := rfl
  have hBridge23 : ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH4) = N3.frac (117316416551886472450359989270656128017649946300) (50056351603188146280683351829580567467035411100297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50056351603188146280683351829580567467035411100297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350394461222317023964783462807063972269247877702079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50056351603188146280683351829580567467035411100297 + (117316416551886472450359989270656128017649946300 : Int) * 7) * (350394461222317023964783462807063972269247877702079 : Int) = (50877566519051351587835871754475160363158960724397 : Int) * 7 * 50056351603188146280683351829580567467035411100297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH4)) = N3.frac (50877566519051351587835871754475160363158960724397) (350394461222317023964783462807063972269247877702079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350394461222317023964783462807063972269247877702079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350394461222317023964783462807063972269247877702079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50877566519051351587835871754475160363158960724397 : Int) * 350394461222317023964783462807063972269247877702079 = (50877566519051351587835871754475160363158960724397 : Int) * 350394461222317023964783462807063972269247877702079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH4)) = q11EdgeS002G025082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 3 2 q11EdgeS002G025082F02LogH4 q11EdgeS002G025082F02LogH3 q11EdgeS002G025082F02LogH4_exact hBridge32
theorem q11EdgeS002G025082F02LogH2_exact : hsum (q11EdgeS002G025082F02LogY ^ 2) 2 4 = q11EdgeS002G025082F02LogH2 := by
  have hBridge1 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt2 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge6 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge8 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogH2 = N3.frac (1314141278495285225246816090479502368567499348610559318868951058596368898336) (6473231188494127544087171000903806560114134042194202238729984908462994843555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F02LogH3 = N3.frac (50877566519051351587835871754475160363158960724397) (350394461222317023964783462807063972269247877702079) := rfl
  have hInt19 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350394461222317023964783462807063972269247877702079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1294646237698825508817434200180761312022826808438840447745996981692598968711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76635114964312233108025 : Int) * (50877566519051351587835871754475160363158960724397 : Int) * (1294646237698825508817434200180761312022826808438840447745996981692598968711 : Int) = (3899008159291943285876378059748211308934508034343774224590815380753985925 : Int) * 3694825064250667468350009 * 350394461222317023964783462807063972269247877702079 := rfl
  have hBridge23 : ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH3) = N3.frac (3899008159291943285876378059748211308934508034343774224590815380753985925) (1294646237698825508817434200180761312022826808438840447745996981692598968711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294646237698825508817434200180761312022826808438840447745996981692598968711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6473231188494127544087171000903806560114134042194202238729984908462994843555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1294646237698825508817434200180761312022826808438840447745996981692598968711 + (3899008159291943285876378059748211308934508034343774224590815380753985925 : Int) * 5) * (6473231188494127544087171000903806560114134042194202238729984908462994843555 : Int) = (1314141278495285225246816090479502368567499348610559318868951058596368898336 : Int) * 5 * 1294646237698825508817434200180761312022826808438840447745996981692598968711 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH3)) = N3.frac (1314141278495285225246816090479502368567499348610559318868951058596368898336) (6473231188494127544087171000903806560114134042194202238729984908462994843555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6473231188494127544087171000903806560114134042194202238729984908462994843555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6473231188494127544087171000903806560114134042194202238729984908462994843555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1314141278495285225246816090479502368567499348610559318868951058596368898336 : Int) * 6473231188494127544087171000903806560114134042194202238729984908462994843555 = (1314141278495285225246816090479502368567499348610559318868951058596368898336 : Int) * 6473231188494127544087171000903806560114134042194202238729984908462994843555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH3)) = q11EdgeS002G025082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 2 3 q11EdgeS002G025082F02LogH3 q11EdgeS002G025082F02LogH2 q11EdgeS002G025082F02LogH3_exact hBridge32
theorem q11EdgeS002G025082F02LogH1_exact : hsum (q11EdgeS002G025082F02LogY ^ 2) 1 5 = q11EdgeS002G025082F02LogH1 := by
  have hBridge1 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt2 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge6 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge8 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogH1 = N3.frac (1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413) (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F02LogH2 = N3.frac (1314141278495285225246816090479502368567499348610559318868951058596368898336) (6473231188494127544087171000903806560114134042194202238729984908462994843555) := rfl
  have hInt19 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6473231188494127544087171000903806560114134042194202238729984908462994843555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76635114964312233108025 : Int) * (1314141278495285225246816090479502368567499348610559318868951058596368898336 : Int) * (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) = (20141873591366888516905783274009873097269321442371701290896487345417262122726109291002178906149280 : Int) * 3694825064250667468350009 * 6473231188494127544087171000903806560114134042194202238729984908462994843555 := rfl
  have hBridge23 : ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH2) = N3.frac (20141873591366888516905783274009873097269321442371701290896487345417262122726109291002178906149280) (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 + (20141873591366888516905783274009873097269321442371701290896487345417262122726109291002178906149280 : Int) * 3) * (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) = (1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413 : Int) * 3 * 4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH2)) = N3.frac (1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413) (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413 : Int) * 4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 = (1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413 : Int) * 4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH2)) = q11EdgeS002G025082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 1 4 q11EdgeS002G025082F02LogH2 q11EdgeS002G025082F02LogH1 q11EdgeS002G025082F02LogH2_exact hBridge32
theorem q11EdgeS002G025082F02LogH0_exact : hsum (q11EdgeS002G025082F02LogY ^ 2) 0 6 = q11EdgeS002G025082F02LogH0 := by
  have hBridge1 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt2 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge6 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge8 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F02LogH0 = N3.frac (17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916) (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F02LogH1 = N3.frac (1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413) (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399) := rfl
  have hInt19 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76635114964312233108025 : Int) * (1614638996387182844568251601566835322762290301215419180545088057316587025357929231922816334302005413 : Int) * (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) = (123738045113993481701756841276385053176341560230175261759539299223754859490198957245694144286052503511975652701091363739325 : Int) * 3694825064250667468350009 * 4783491368387447868154037454878476348995062939319142437762574709913509289705609367895442466187568399 := rfl
  have hBridge23 : ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH1) = N3.frac (123738045113993481701756841276385053176341560230175261759539299223754859490198957245694144286052503511975652701091363739325) (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 + (123738045113993481701756841276385053176341560230175261759539299223754859490198957245694144286052503511975652701091363739325 : Int) * 1) * (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) = (17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916 : Int) * 1 * 17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH1)) = N3.frac (17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916) (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916 : Int) * 17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 = (17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916 : Int) * 17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F02LogY ^ 2) * q11EdgeS002G025082F02LogH1)) = q11EdgeS002G025082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 0 5 q11EdgeS002G025082F02LogH1 q11EdgeS002G025082F02LogH0 q11EdgeS002G025082F02LogH1_exact hBridge32
theorem q11EdgeS002G025082F02LogP0_exact : (q11EdgeS002G025082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F02LogP0 := by
  have hBridge1 : q11EdgeS002G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082F02LogP1_exact : (q11EdgeS002G025082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F02LogP1 := by
  have hBridge1 : q11EdgeS002G025082F02LogP1 = N3.frac (76635114964312233108025) (3694825064250667468350009) := rfl
  have hBridge2 : q11EdgeS002G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt4 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge8 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge10 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76635114964312233108025 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1 * 3694825064250667468350009 := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogP0 * (q11EdgeS002G025082F02LogY ^ 2)) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76635114964312233108025 : Int) * 3694825064250667468350009 = (76635114964312233108025 : Int) * 3694825064250667468350009 := rfl
  have hBridge19 : (q11EdgeS002G025082F02LogP0 * (q11EdgeS002G025082F02LogY ^ 2)) = q11EdgeS002G025082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 0 q11EdgeS002G025082F02LogP0 q11EdgeS002G025082F02LogP1 q11EdgeS002G025082F02LogP0_exact hBridge19
theorem q11EdgeS002G025082F02LogP2_exact : (q11EdgeS002G025082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F02LogP2 := by
  have hBridge1 : q11EdgeS002G025082F02LogP2 = N3.frac (5872940845593352761554223301485946951319400625) (13651732255414948985640914135340154763736930300081) := rfl
  have hBridge2 : q11EdgeS002G025082F02LogP1 = N3.frac (76635114964312233108025) (3694825064250667468350009) := rfl
  have hBridge3 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt4 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge8 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge10 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge9.trans hBridge8
  have hInt11 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13651732255414948985640914135340154763736930300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76635114964312233108025 : Int) * (76635114964312233108025 : Int) * (13651732255414948985640914135340154763736930300081 : Int) = (5872940845593352761554223301485946951319400625 : Int) * 3694825064250667468350009 * 3694825064250667468350009 := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogP1 * (q11EdgeS002G025082F02LogY ^ 2)) = N3.frac (5872940845593352761554223301485946951319400625) (13651732255414948985640914135340154763736930300081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13651732255414948985640914135340154763736930300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13651732255414948985640914135340154763736930300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5872940845593352761554223301485946951319400625 : Int) * 13651732255414948985640914135340154763736930300081 = (5872940845593352761554223301485946951319400625 : Int) * 13651732255414948985640914135340154763736930300081 := rfl
  have hBridge19 : (q11EdgeS002G025082F02LogP1 * (q11EdgeS002G025082F02LogY ^ 2)) = q11EdgeS002G025082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 1 q11EdgeS002G025082F02LogP1 q11EdgeS002G025082F02LogP2 q11EdgeS002G025082F02LogP1_exact hBridge19
theorem q11EdgeS002G025082F02LogP3_exact : (q11EdgeS002G025082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F02LogP3 := by
  have hBridge1 : q11EdgeS002G025082F02LogP3 = N3.frac (450073496880651688249381366187123468515755412197919182331623877515625) (50440762507746448395484449357691999169720525004110666795298583702309050729) := rfl
  have hBridge2 : q11EdgeS002G025082F02LogP2 = N3.frac (5872940845593352761554223301485946951319400625) (13651732255414948985640914135340154763736930300081) := rfl
  have hBridge3 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt4 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge8 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge10 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge9.trans hBridge8
  have hInt11 : (13651732255414948985640914135340154763736930300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50440762507746448395484449357691999169720525004110666795298583702309050729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5872940845593352761554223301485946951319400625 : Int) * (76635114964312233108025 : Int) * (50440762507746448395484449357691999169720525004110666795298583702309050729 : Int) = (450073496880651688249381366187123468515755412197919182331623877515625 : Int) * 13651732255414948985640914135340154763736930300081 * 3694825064250667468350009 := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogP2 * (q11EdgeS002G025082F02LogY ^ 2)) = N3.frac (450073496880651688249381366187123468515755412197919182331623877515625) (50440762507746448395484449357691999169720525004110666795298583702309050729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50440762507746448395484449357691999169720525004110666795298583702309050729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50440762507746448395484449357691999169720525004110666795298583702309050729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450073496880651688249381366187123468515755412197919182331623877515625 : Int) * 50440762507746448395484449357691999169720525004110666795298583702309050729 = (450073496880651688249381366187123468515755412197919182331623877515625 : Int) * 50440762507746448395484449357691999169720525004110666795298583702309050729 := rfl
  have hBridge19 : (q11EdgeS002G025082F02LogP2 * (q11EdgeS002G025082F02LogY ^ 2)) = q11EdgeS002G025082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 2 q11EdgeS002G025082F02LogP2 q11EdgeS002G025082F02LogP3 q11EdgeS002G025082F02LogP2_exact hBridge19
theorem q11EdgeS002G025082F02LogP4_exact : (q11EdgeS002G025082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F02LogP4 := by
  have hBridge1 : q11EdgeS002G025082F02LogP4 = N3.frac (34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625) (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561) := rfl
  have hBridge2 : q11EdgeS002G025082F02LogP3 = N3.frac (450073496880651688249381366187123468515755412197919182331623877515625) (50440762507746448395484449357691999169720525004110666795298583702309050729) := rfl
  have hBridge3 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt4 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge8 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge10 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge9.trans hBridge8
  have hInt11 : (50440762507746448395484449357691999169720525004110666795298583702309050729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (450073496880651688249381366187123468515755412197919182331623877515625 : Int) * (76635114964312233108025 : Int) * (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 : Int) = (34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625 : Int) * 50440762507746448395484449357691999169720525004110666795298583702309050729 * 3694825064250667468350009 := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogP3 * (q11EdgeS002G025082F02LogY ^ 2)) = N3.frac (34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625) (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625 : Int) * 186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 = (34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625 : Int) * 186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 := rfl
  have hBridge19 : (q11EdgeS002G025082F02LogP3 * (q11EdgeS002G025082F02LogY ^ 2)) = q11EdgeS002G025082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 3 q11EdgeS002G025082F02LogP3 q11EdgeS002G025082F02LogP4 q11EdgeS002G025082F02LogP3_exact hBridge19
theorem q11EdgeS002G025082F02LogP5_exact : (q11EdgeS002G025082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F02LogP5 := by
  have hBridge1 : q11EdgeS002G025082F02LogP5 = N3.frac (2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625) (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049) := rfl
  have hBridge2 : q11EdgeS002G025082F02LogP4 = N3.frac (34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625) (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561) := rfl
  have hBridge3 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt4 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge8 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge10 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge9.trans hBridge8
  have hInt11 : (186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34491434175838765363002754918739157061415476663401837005596144728954546170834505509250390625 : Int) * (76635114964312233108025 : Int) * (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 : Int) = (2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625 : Int) * 186369793573536929928079381358901675934872582051395159912827586100526335962556209138783472708606561 * 3694825064250667468350009 := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogP4 * (q11EdgeS002G025082F02LogY ^ 2)) = N3.frac (2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625) (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625 : Int) * 688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 = (2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625 : Int) * 688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 := rfl
  have hBridge19 : (q11EdgeS002G025082F02LogP4 * (q11EdgeS002G025082F02LogY ^ 2)) = q11EdgeS002G025082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 4 q11EdgeS002G025082F02LogP4 q11EdgeS002G025082F02LogP5 q11EdgeS002G025082F02LogP4_exact hBridge19
theorem q11EdgeS002G025082F02LogP6_exact : (q11EdgeS002G025082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F02LogP6 := by
  have hBridge1 : q11EdgeS002G025082F02LogP6 = N3.frac (202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625) (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441) := rfl
  have hBridge2 : q11EdgeS002G025082F02LogP5 = N3.frac (2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625) (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049) := rfl
  have hBridge3 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hInt4 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge8 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge10 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge9.trans hBridge8
  have hInt11 : (688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2643255023349411742414499157516860846844942745992213290337100874996366008919027512679368071271850047352789072265625 : Int) * (76635114964312233108025 : Int) * (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 : Int) = (202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625 : Int) * 688603784514727220159871694734929459691212266367490232751937708408873089960837047721313459509135140006214876953324221809049 * 3694825064250667468350009 := rfl
  have hBridge15 : (q11EdgeS002G025082F02LogP5 * (q11EdgeS002G025082F02LogY ^ 2)) = N3.frac (202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625) (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625 : Int) * 2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 = (202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625 : Int) * 2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 := rfl
  have hBridge19 : (q11EdgeS002G025082F02LogP5 * (q11EdgeS002G025082F02LogY ^ 2)) = q11EdgeS002G025082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02LogY ^ 2) 5 q11EdgeS002G025082F02LogP5 q11EdgeS002G025082F02LogP6 q11EdgeS002G025082F02LogP5_exact hBridge19
def q11EdgeS002G025082F02LogPositive : QI := ⟨((1745850310787 : Rat) / 549755813888), ((872925155407 : Rat) / 274877906944)⟩
theorem q11EdgeS002G025082F02LogPositive_exact : logPos q11EdgeS002G025082F02LogArgument q11EdgeS002G025082F02LogK = q11EdgeS002G025082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082F02LogArgument q11EdgeS002G025082F02LogK q11EdgeS002G025082F02LogDown q11EdgeS002G025082F02LogUp q11EdgeS002G025082F02LogY q11EdgeS002G025082F02LogH0 q11EdgeS002G025082F02LogP6 q11EdgeS002G025082F02LogPositive
    q11EdgeS002G025082F02LogDown_exact q11EdgeS002G025082F02LogUp_exact q11EdgeS002G025082F02LogY_exact q11EdgeS002G025082F02LogH0_exact q11EdgeS002G025082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F02LogDown = N3.frac (822681147221) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082F02LogUp = N3.frac (411340573611) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G025082F02LogY = N3.frac (-276830480555) (1922192774997) := rfl
  have hBridge7 : q11EdgeS002G025082F02LogH0 = N3.frac (17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916) (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591) := rfl
  have hBridge8 : q11EdgeS002G025082F02LogP6 = N3.frac (202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625) (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (822681147221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822681147220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922192774997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922192774996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276830480555 : Int) * 1 < (0 : Int) * 1922192774997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276830480554 rfl
  have hBridge16 : q11EdgeS002G025082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082F02LogY) = N3.frac (276830480555) (1922192774997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276830480555) (1922192774997))
  have hInt18 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276830480555 : Int) * (17797901847658658799138463672806241185250789730329091235725940481718164168485016515426072938353854430338157494503079723504916 : Int) * (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 : Int) = (-4927001721358068916972280118527362032716208899240261185082450887833367578834089108282511342100978412587027910356562330785342425184908380 : Int) * 1922192774997 * 17674163802544665317436706831529856132074448170098915973966401182494409308994817558180378794067801926826181841801988359765591 := rfl
  have hBridge22 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0) = N3.frac (-4927001721358068916972280118527362032716208899240261185082450887833367578834089108282511342100978412587027910356562330785342425184908380) (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4927001721358068916972280118527362032716208899240261185082450887833367578834089108282511342100978412587027910356562330785342425184908380 : Int) * (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 : Int) = (-9854003442716137833944560237054724065432417798480522370164901775666735157668178216565022684201956825174055820713124661570684850369816760 : Int) * 1 * 33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) = N3.frac (-9854003442716137833944560237054724065432417798480522370164901775666735157668178216565022684201956825174055820713124661570684850369816760) (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4890578415723770624995226433649851173474192797218847705995947173202114023971225046852636264229919672276660380849208760140113832244262471822050523851790752480677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276830480555 : Int) * (202566152594377984952949778650675285556127817524662945742626762737902166881899585170807592643633538264035993874095780575998252422119140625 : Int) * (4890578415723770624995226433649851173474192797218847705995947173202114023971225046852636264229919672276660380849208760140113832244262471822050523851790752480677 : Int) = (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875 : Int) * 1922192774997 * 2544270522362879777530281827733142956464079013140729312664994987893505639118274993916773560451901081023476474201334561546626266935636749869095431441 := rfl
  have hBridge32 : ((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) = N3.frac (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875) (4890578415723770624995226433649851173474192797218847705995947173202114023971225046852636264229919672276660380849208760140113832244262471822050523851790752480677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922192774997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276830480555 : Int) * (-276830480555 : Int) * (3694825064250667468350009 : Int) = (76635114964312233108025 : Int) * 1922192774997 * 1922192774997 := rfl
  have hBridge37 : (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) = N3.frac (76635114964312233108025) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082F02LogY ^ 2) = (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogY) := pow_two q11EdgeS002G025082F02LogY
  have hBridge39 : (q11EdgeS002G025082F02LogY ^ 2) = N3.frac (76635114964312233108025) (3694825064250667468350009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3694825064250667468350009 - (76635114964312233108025 : Int) * 1) * (3694825064250667468350009 : Int) = (3618189949286355235241984 : Int) * 1 * 3694825064250667468350009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2)) = N3.frac (3618189949286355235241984) (3694825064250667468350009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4890578415723770624995226433649851173474192797218847705995947173202114023971225046852636264229919672276660380849208760140113832244262471822050523851790752480677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3694825064250667468350009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4789141938322645059115289640745655097295511172945988851288074663687643070998235254439899682774216029306762550695141010559510610862655188572749641767286946660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3618189949286355235241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875 : Int) * 3694825064250667468350009 * (4789141938322645059115289640745655097295511172945988851288074663687643070998235254439899682774216029306762550695141010559510610862655188572749641767286946660352 : Int) = (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875 : Int) * 4890578415723770624995226433649851173474192797218847705995947173202114023971225046852636264229919672276660380849208760140113832244262471822050523851790752480677 * (3618189949286355235241984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))) = N3.frac (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875) (4789141938322645059115289640745655097295511172945988851288074663687643070998235254439899682774216029306762550695141010559510610862655188572749641767286946660352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4789141938322645059115289640745655097295511172945988851288074663687643070998235254439899682774216029306762550695141010559510610862655188572749641767286946660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875 : Int) * (2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 : Int) = (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875 : Int) * 1 * 4789141938322645059115289640745655097295511172945988851288074663687643070998235254439899682774216029306762550695141010559510610862655188572749641767286946660352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2)))) = N3.frac (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875) (2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G025082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G025082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G025082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411340573611 : Int) * 1099511627776 - (822681147221 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G025082F02LogUp - q11EdgeS002G025082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822681147221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (822681147221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (822681147221 : Int) = (1 : Int) * 1099511627776 * (822681147221 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082F02LogUp - q11EdgeS002G025082F02LogDown) / q11EdgeS002G025082F02LogDown) = N3.frac (1) (822681147221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9854003442716137833944560237054724065432417798480522370164901775666735157668178216565022684201956825174055820713124661570684850369816760 : Int) * 2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 - (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875 : Int) * 33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227) * (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) = (-53480484329320898340436400147194899860893884694611041842905359963346368996506103955562013513078999465504898449062506959222821598560940612919650286695485232887135 : Int) * 33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 * 2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) = N3.frac (-53480484329320898340436400147194899860893884694611041842905359963346368996506103955562013513078999465504898449062506959222821598560940612919650286695485232887135) (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53480484329320898340436400147194899860893884694611041842905359963346368996506103955562013513078999465504898449062506959222821598560940612919650286695485232887135 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552) * (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 : Int) = (55841322927642124962986328916032457422685027482652018498040803879338017149154590949965634251032336324433713928461423502901635266577223106907601579916109944038794471050770308817 : Int) * 184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) + ((q11EdgeS002G025082F02LogK : Rat) * L2.lo)) = N3.frac (55841322927642124962986328916032457422685027482652018498040803879338017149154590949965634251032336324433713928461423502901635266577223106907601579916109944038794471050770308817) (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9854003442716137833944560237054724065432417798480522370164901775666735157668178216565022684201956825174055820713124661570684850369816760 : Int) * 2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 + (56076485366879117565837646288647318775764714150355793834333258076737424370492068094089817628979755258948064657982971102951430916855434410682373046875 : Int) * 33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227) * (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) = (-53480484320685119593937016042055902332442197603143275863750567712859047252688540602506235026589167550642016139184505001893444048706420251723913387450399783668385 : Int) * 33973149965364859796562285395407521533368360466279883975980007697820310848095097594850481812045800587494162011367496460250113748725728227 * 2394570969161322529557644820372827548647755586472994425644037331843821535499117627219949841387108014653381275347570505279755305431327594286374820883643473330176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) = N3.frac (-53480484320685119593937016042055902332442197603143275863750567712859047252688540602506235026589167550642016139184505001893444048706420251723913387450399783668385) (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822681147221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53480484320685119593937016042055902332442197603143275863750567712859047252688540602506235026589167550642016139184505001893444048706420251723913387450399783668385 : Int) * 822681147221 + (1 : Int) * 184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552) * (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) = (-53480484320460996353422437191955893020697746428367110158651593383321242069796560080659774915637009735767013977452780182801349619213935127836209890118561221069473 : Int) * 184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 * 822681147221 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) + ((q11EdgeS002G025082F02LogUp - q11EdgeS002G025082F02LogDown) / q11EdgeS002G025082F02LogDown)) = N3.frac (-53480484320460996353422437191955893020697746428367110158651593383321242069796560080659774915637009735767013977452780182801349619213935127836209890118561221069473) (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53480484320460996353422437191955893020697746428367110158651593383321242069796560080659774915637009735767013977452780182801349619213935127836209890118561221069473 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552) * (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 : Int) = (55841322928487071060163440806669484783036192445619649865770291535055602691888975319592834367057226271964228184036962458786857107469616231451377728632844366304602224236061860143 : Int) * 184381964625421834775938651168707721245877180158420570774590874551974258233432057295936137786807317128310358201762928906541158518212224760050861208040547446423552 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) + ((q11EdgeS002G025082F02LogUp - q11EdgeS002G025082F02LogDown) / q11EdgeS002G025082F02LogDown)) + ((q11EdgeS002G025082F02LogK : Rat) * L2.hi)) = N3.frac (55841322928487071060163440806669484783036192445619649865770291535055602691888975319592834367057226271964228184036962458786857107469616231451377728632844366304602224236061860143) (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491700621574 : Int) * 17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 ≤ (55841322927642124962986328916032457422685027482652018498040803879338017149154590949965634251032336324433713928461423502901635266577223106907601579916109944038794471050770308817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11358054782468107992558455808060401900971534105885520839564695848672628963463655545545011111913817269541000677245469805973610062892920548383709114304457632941371386069874900992 rfl
  have hInt115 : (55841322927642124962986328916032457422685027482652018498040803879338017149154590949965634251032336324433713928461423502901635266577223106907601579916109944038794471050770308817 : Int) * 1099511627776 < ((3491700621574 : Int)+1) * 17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6225979624710945769490136870840099469065275830487290551749894085864711032247867252605636794085110526661693090470263617883235651505675715506639435351508882258628613930125099007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) + ((q11EdgeS002G025082F02LogK : Rat) * L2.lo))) = N3.frac (3491700621574) 1099511627776 := root129_rdn_cert (3491700621574 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491700621628 : Int)-1) * 17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 < (55841322928487071060163440806669484783036192445619649865770291535055602691888975319592834367057226271964228184036962458786857107469616231451377728632844366304602224236061860143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8432289892162832048785890383891740699459732209492726672432182758600977444807401099383480834505604649031952102171319644023232023005329207496154139107453179582533925660386131967 rfl
  have hInt119 : (55841322928487071060163440806669484783036192445619649865770291535055602691888975319592834367057226271964228184036962458786857107469616231451377728632844366304602224236061860143 : Int) * 1099511627776 ≤ (3491700621628 : Int) * 17584034407179053762048592678900501370036809936372811391314589934537339995711522798150647905998927796202693767715733423856845714398596263890348549655966515200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9151744515016221713262702295008760670577077726880084718882407175936362550904121698767167071493323147170741665544413779833613691393267056394194410548513335617466074339613868032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) + ((q11EdgeS002G025082F02LogUp - q11EdgeS002G025082F02LogDown) / q11EdgeS002G025082F02LogDown)) + ((q11EdgeS002G025082F02LogK : Rat) * L2.hi))) = N3.frac (3491700621628) 1099511627776 := root129_rup_cert (3491700621628 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082F02LogPositive.lo = N3.frac (1745850310787) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G025082F02LogPositive.hi = N3.frac (872925155407) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491700621574 : Int) * 549755813888 = (1745850310787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) + ((q11EdgeS002G025082F02LogK : Rat) * L2.lo))) = q11EdgeS002G025082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491700621628 : Int) * 274877906944 = (872925155407 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082F02LogY * q11EdgeS002G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F02LogY) * q11EdgeS002G025082F02LogP6) / ((1 : Rat) - (q11EdgeS002G025082F02LogY ^ 2))))) + ((q11EdgeS002G025082F02LogUp - q11EdgeS002G025082F02LogDown) / q11EdgeS002G025082F02LogDown)) + ((q11EdgeS002G025082F02LogK : Rat) * L2.hi))) = q11EdgeS002G025082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082F02LogValue : QI := ⟨((1745850310787 : Rat) / 549755813888), ((872925155407 : Rat) / 274877906944)⟩
theorem q11EdgeS002G025082F02LogValue_exact : logI q11EdgeS002G025082F02LogArgument = q11EdgeS002G025082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082F02LogArgument q11EdgeS002G025082F02LogK q11EdgeS002G025082F02LogPositive q11EdgeS002G025082F02LogValue q11EdgeS002G025082F02LogK_exact q11EdgeS002G025082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F02LogArgument = N3.frac (606478109963240271852314380706752135367049001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (606478109963240271852314380706752135367049001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606478109963240271852314380706752135367049000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F02LogPositive.lo = N3.frac (1745850310787) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G025082F02LogPositive.hi = N3.frac (872925155407) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G025082F02LogValue.lo = N3.frac (1745850310787) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G025082F02LogValue.hi = N3.frac (872925155407) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745850310787 : Int) * 549755813888 = (1745850310787 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G025082F02LogPositive.lo = q11EdgeS002G025082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (872925155407 : Int) * 274877906944 = (872925155407 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G025082F02LogPositive.hi = q11EdgeS002G025082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082F02AtanMagnitude : Rat := ((24609265267979383399501 : Rat) / 928532677650000000000)
def q11EdgeS002G025082F02AtanReduced : Rat := ((928532677650000000000 : Rat) / 24609265267979383399501)
def q11EdgeS002G025082F02AtanRatio : Rat := ((928532677650000000000 : Rat) / 24609265267979383399501)
def q11EdgeS002G025082F02AtanDown : Rat := ((5185711889 : Rat) / 137438953472)
def q11EdgeS002G025082F02AtanUp : Rat := ((41485695113 : Rat) / 1099511627776)
def q11EdgeS002G025082F02AtanIndex : Nat := 0
theorem q11EdgeS002G025082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082F02AtanArgument = q11EdgeS002G025082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082F02AtanArgument = N3.frac (24609265267979383399501) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (24609265267979383399501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24609265267979383399501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082F02AtanMagnitude = N3.frac (24609265267979383399501) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24609265267979383399501 : Int) * 928532677650000000000 = (24609265267979383399501 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082F02AtanArgument = q11EdgeS002G025082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082F02AtanMagnitude = q11EdgeS002G025082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G025082F02AtanMagnitude = N3.frac (24609265267979383399501) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (24609265267979383399501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23680732590329383399500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (24609265267979383399501 : Int) = (928532677650000000000 : Int) * 1 * (24609265267979383399501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082F02AtanMagnitude) = N3.frac (928532677650000000000) (24609265267979383399501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082F02AtanReduced = N3.frac (928532677650000000000) (24609265267979383399501) := rfl
  have hInt14 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 24609265267979383399501 = (928532677650000000000 : Int) * 24609265267979383399501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082F02AtanMagnitude) = q11EdgeS002G025082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082F02AtanIndex_exact : atIdx q11EdgeS002G025082F02AtanReduced = q11EdgeS002G025082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G025082F02AtanReduced = N3.frac (928532677650000000000) (24609265267979383399501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24609265267979383399501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24609265267979383399500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (928532677650000000000 : Int) * 8 < (1 : Int) * 24609265267979383399501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17181003846779383399500 rfl
  have hBridge13 : q11EdgeS002G025082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082F02AtanIndex]
theorem q11EdgeS002G025082F02AtanRatio_exact : (q11EdgeS002G025082F02AtanReduced - (q11EdgeS002G025082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082F02AtanReduced * ((q11EdgeS002G025082F02AtanIndex : Rat) / 4)) = q11EdgeS002G025082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G025082F02AtanReduced = N3.frac (928532677650000000000) (24609265267979383399501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 1 - (0 : Int) * 24609265267979383399501) * (24609265267979383399501 : Int) = (928532677650000000000 : Int) * 24609265267979383399501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082F02AtanReduced - ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (928532677650000000000) (24609265267979383399501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24609265267979383399501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082F02AtanReduced * ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082F02AtanReduced * ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (928532677650000000000 : Int) * 1 * (24609265267979383399501 : Int) = (928532677650000000000 : Int) * 24609265267979383399501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F02AtanReduced - ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F02AtanReduced * ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (928532677650000000000) (24609265267979383399501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082F02AtanRatio = N3.frac (928532677650000000000) (24609265267979383399501) := rfl
  have hInt35 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24609265267979383399501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (928532677650000000000 : Int) * 24609265267979383399501 = (928532677650000000000 : Int) * 24609265267979383399501 := rfl
  have hBridge38 : ((q11EdgeS002G025082F02AtanReduced - ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F02AtanReduced * ((q11EdgeS002G025082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082F02AtanDown_exact : rdn q11EdgeS002G025082F02AtanRatio = q11EdgeS002G025082F02AtanDown := by
  have hBridge1 : q11EdgeS002G025082F02AtanRatio = N3.frac (928532677650000000000) (24609265267979383399501) := rfl
  have hInt2 : 0 < (24609265267979383399501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41485695112 : Int) * 24609265267979383399501 ≤ (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8435718392947421060888 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 < ((41485695112 : Int)+1) * 24609265267979383399501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16173546875031962338612 rfl
  have hBridge5 : (rdn q11EdgeS002G025082F02AtanRatio) = N3.frac (41485695112) 1099511627776 := root129_rdn_cert (41485695112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41485695112 : Int) * 137438953472 = (5185711889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082F02AtanRatio) = q11EdgeS002G025082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082F02AtanUp_exact : rup q11EdgeS002G025082F02AtanRatio = q11EdgeS002G025082F02AtanUp := by
  have hBridge1 : q11EdgeS002G025082F02AtanRatio = N3.frac (928532677650000000000) (24609265267979383399501) := rfl
  have hInt2 : 0 < (24609265267979383399501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41485695113 : Int)-1) * 24609265267979383399501 < (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8435718392947421060887 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 ≤ (41485695113 : Int) * 24609265267979383399501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16173546875031962338613 rfl
  have hBridge5 : (rup q11EdgeS002G025082F02AtanRatio) = N3.frac (41485695113) 1099511627776 := root129_rup_cert (41485695113 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F02AtanUp = N3.frac (41485695113) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41485695113 : Int) * 1099511627776 = (41485695113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082F02AtanRatio) = q11EdgeS002G025082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082F02AtanH0 : Rat := ((8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G025082F02AtanH1 : Rat := ((146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G025082F02AtanH2 : Rat := ((4666066366172581431203810494735817674487105926270303440011848171386277 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G025082F02AtanH3 : Rat := ((35285312409046317651560730779012924239143718399 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G025082F02AtanH4 : Rat := ((207542100776102945867735 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G025082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F02AtanP1 : Rat := ((26891607795715948321 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G025082F02AtanP2 : Rat := ((723158569838610764925154106388342719041 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G025082F02AtanP3 : Rat := ((19446896634210781301924901377049706133629439868264978680161 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G025082F02AtanP4 : Rat := ((522958317131024883125807686408887438774558081842833672910781132124157063959681 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G025082F02AtanP5 : Rat := ((14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G025082F02AtanP6 : Rat := ((378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G025082F02AtanH6_exact : hsum (-q11EdgeS002G025082F02AtanDown ^ 2) 6 0 = q11EdgeS002G025082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge8 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (-26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082F02AtanH5_exact : hsum (-q11EdgeS002G025082F02AtanDown ^ 2) 5 1 = q11EdgeS002G025082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge8 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (-26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-26891607795715948321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH6)) = q11EdgeS002G025082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F02AtanDown ^ 2) 5 0 q11EdgeS002G025082F02AtanH6 q11EdgeS002G025082F02AtanH5 q11EdgeS002G025082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f907c3956384624c : q11EdgeS002G025082F02AtanH4 = N3.frac (207542100776102945867735) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanH4_exact : hsum (-q11EdgeS002G025082F02AtanDown ^ 2) 4 2 = q11EdgeS002G025082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge8 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (-26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F02AtanH4 = N3.frac (207542100776102945867735) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f907c3956384624c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26891607795715948321 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-26891607795715948321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH5) = N3.frac (-26891607795715948321) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-26891607795715948321 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207542100776102945867735 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH5)) = N3.frac (207542100776102945867735) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207542100776102945867735 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207542100776102945867735 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH5)) = q11EdgeS002G025082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F02AtanDown ^ 2) 4 1 q11EdgeS002G025082F02AtanH5 q11EdgeS002G025082F02AtanH4 q11EdgeS002G025082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b1cd7ea2b705853e : q11EdgeS002G025082F02AtanH3 = N3.frac (35285312409046317651560730779012924239143718399) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanH3_exact : hsum (-q11EdgeS002G025082F02AtanDown ^ 2) 3 3 = q11EdgeS002G025082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge8 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (-26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F02AtanH3 = N3.frac (35285312409046317651560730779012924239143718399) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b1cd7ea2b705853e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F02AtanH4 = N3.frac (207542100776102945867735) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f907c3956384624c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-26891607795715948321 : Int) * (207542100776102945867735 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5581140775169914947406709266011483761322935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH4) = N3.frac (-5581140775169914947406709266011483761322935) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5581140775169914947406709266011483761322935 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35285312409046317651560730779012924239143718399 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH4)) = N3.frac (35285312409046317651560730779012924239143718399) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35285312409046317651560730779012924239143718399 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35285312409046317651560730779012924239143718399 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH4)) = q11EdgeS002G025082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F02AtanDown ^ 2) 3 2 q11EdgeS002G025082F02AtanH4 q11EdgeS002G025082F02AtanH3 q11EdgeS002G025082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c34a41a232ef4eac : q11EdgeS002G025082F02AtanH2 = N3.frac (4666066366172581431203810494735817674487105926270303440011848171386277) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanH2_exact : hsum (-q11EdgeS002G025082F02AtanDown ^ 2) 2 4 = q11EdgeS002G025082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge8 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (-26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F02AtanH2 = N3.frac (4666066366172581431203810494735817674487105926270303440011848171386277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c34a41a232ef4eac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F02AtanH3 = N3.frac (35285312409046317651560730779012924239143718399) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b1cd7ea2b705853e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-26891607795715948321 : Int) * (35285312409046317651560730779012924239143718399 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-948878782253382644449973818066667944105868986970148467870460858079 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH3) = N3.frac (-948878782253382644449973818066667944105868986970148467870460858079) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-948878782253382644449973818066667944105868986970148467870460858079 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666066366172581431203810494735817674487105926270303440011848171386277 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH3)) = N3.frac (4666066366172581431203810494735817674487105926270303440011848171386277) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666066366172581431203810494735817674487105926270303440011848171386277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666066366172581431203810494735817674487105926270303440011848171386277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH3)) = q11EdgeS002G025082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F02AtanDown ^ 2) 2 3 q11EdgeS002G025082F02AtanH3 q11EdgeS002G025082F02AtanH2 q11EdgeS002G025082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c0b1c7ff34015f1b : q11EdgeS002G025082F02AtanH1 = N3.frac (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanH1_exact : hsum (-q11EdgeS002G025082F02AtanDown ^ 2) 1 5 = q11EdgeS002G025082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge8 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (-26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F02AtanH1 = N3.frac (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c0b1c7ff34015f1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F02AtanH2 = N3.frac (4666066366172581431203810494735817674487105926270303440011848171386277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c34a41a232ef4eac
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26891607795715948321 : Int) * (4666066366172581431203810494735817674487105926270303440011848171386277 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-125478026667894577511168477405846666173444518356492355288500304718044709447640140260590917 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH2) = N3.frac (-125478026667894577511168477405846666173444518356492355288500304718044709447640140260590917) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-125478026667894577511168477405846666173444518356492355288500304718044709447640140260590917 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH2)) = N3.frac (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH2)) = q11EdgeS002G025082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F02AtanDown ^ 2) 1 4 q11EdgeS002G025082F02AtanH2 q11EdgeS002G025082F02AtanH1 q11EdgeS002G025082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_404fdcaca123bd40 : q11EdgeS002G025082F02AtanH0 = N3.frac (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanH0_exact : hsum (-q11EdgeS002G025082F02AtanDown ^ 2) 0 6 = q11EdgeS002G025082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge8 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (-26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F02AtanH0 = N3.frac (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_404fdcaca123bd40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F02AtanH1 = N3.frac (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c0b1c7ff34015f1b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26891607795715948321 : Int) * (146923056514977819774992254654646139334729430149403280737507888383051355367218228337353407163 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3950997211948592388141373342755653456008464396327432871384092538111564188290501819354797002753062429026979223323 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH1) = N3.frac (-3950997211948592388141373342755653456008464396327432871384092538111564188290501819354797002753062429026979223323) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3950997211948592388141373342755653456008464396327432871384092538111564188290501819354797002753062429026979223323 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH1)) = N3.frac (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F02AtanDown ^ 2)) * q11EdgeS002G025082F02AtanH1)) = q11EdgeS002G025082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F02AtanDown ^ 2) 0 5 q11EdgeS002G025082F02AtanH1 q11EdgeS002G025082F02AtanH0 q11EdgeS002G025082F02AtanH1_exact hBridge33
theorem q11EdgeS002G025082F02AtanP0_exact : (q11EdgeS002G025082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2869230fa1e9ec17 : q11EdgeS002G025082F02AtanP1 = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanP1_exact : (q11EdgeS002G025082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G025082F02AtanP1 = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2869230fa1e9ec17
  have hBridge2 : q11EdgeS002G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge10 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (26891607795715948321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02AtanP0 * (q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26891607795715948321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (26891607795715948321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F02AtanP0 * (q11EdgeS002G025082F02AtanDown ^ 2)) = q11EdgeS002G025082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02AtanDown ^ 2) 0 q11EdgeS002G025082F02AtanP0 q11EdgeS002G025082F02AtanP1 q11EdgeS002G025082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_697e85efe2b46937 : q11EdgeS002G025082F02AtanP2 = N3.frac (723158569838610764925154106388342719041) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanP2_exact : (q11EdgeS002G025082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G025082F02AtanP2 = N3.frac (723158569838610764925154106388342719041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_697e85efe2b46937
  have hBridge2 : q11EdgeS002G025082F02AtanP1 = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2869230fa1e9ec17
  have hBridge3 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge10 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26891607795715948321 : Int) * (26891607795715948321 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (723158569838610764925154106388342719041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02AtanP1 * (q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (723158569838610764925154106388342719041) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723158569838610764925154106388342719041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (723158569838610764925154106388342719041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F02AtanP1 * (q11EdgeS002G025082F02AtanDown ^ 2)) = q11EdgeS002G025082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02AtanDown ^ 2) 1 q11EdgeS002G025082F02AtanP1 q11EdgeS002G025082F02AtanP2 q11EdgeS002G025082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e97c380d6d4f0bb2 : q11EdgeS002G025082F02AtanP3 = N3.frac (19446896634210781301924901377049706133629439868264978680161) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanP3_exact : (q11EdgeS002G025082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G025082F02AtanP3 = N3.frac (19446896634210781301924901377049706133629439868264978680161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e97c380d6d4f0bb2
  have hBridge2 : q11EdgeS002G025082F02AtanP2 = N3.frac (723158569838610764925154106388342719041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_697e85efe2b46937
  have hBridge3 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge10 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (723158569838610764925154106388342719041 : Int) * (26891607795715948321 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (19446896634210781301924901377049706133629439868264978680161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02AtanP2 * (q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (19446896634210781301924901377049706133629439868264978680161) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19446896634210781301924901377049706133629439868264978680161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (19446896634210781301924901377049706133629439868264978680161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F02AtanP2 * (q11EdgeS002G025082F02AtanDown ^ 2)) = q11EdgeS002G025082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02AtanDown ^ 2) 2 q11EdgeS002G025082F02AtanP2 q11EdgeS002G025082F02AtanP3 q11EdgeS002G025082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a593c4723996fd7 : q11EdgeS002G025082F02AtanP4 = N3.frac (522958317131024883125807686408887438774558081842833672910781132124157063959681) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanP4_exact : (q11EdgeS002G025082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G025082F02AtanP4 = N3.frac (522958317131024883125807686408887438774558081842833672910781132124157063959681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2a593c4723996fd7
  have hBridge2 : q11EdgeS002G025082F02AtanP3 = N3.frac (19446896634210781301924901377049706133629439868264978680161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e97c380d6d4f0bb2
  have hBridge3 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge10 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19446896634210781301924901377049706133629439868264978680161 : Int) * (26891607795715948321 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (522958317131024883125807686408887438774558081842833672910781132124157063959681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02AtanP3 * (q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (522958317131024883125807686408887438774558081842833672910781132124157063959681) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (522958317131024883125807686408887438774558081842833672910781132124157063959681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (522958317131024883125807686408887438774558081842833672910781132124157063959681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F02AtanP3 * (q11EdgeS002G025082F02AtanDown ^ 2)) = q11EdgeS002G025082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02AtanDown ^ 2) 3 q11EdgeS002G025082F02AtanP3 q11EdgeS002G025082F02AtanP4 q11EdgeS002G025082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac77942df7d2534a : q11EdgeS002G025082F02AtanP5 = N3.frac (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanP5_exact : (q11EdgeS002G025082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G025082F02AtanP5 = N3.frac (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ac77942df7d2534a
  have hBridge2 : q11EdgeS002G025082F02AtanP4 = N3.frac (522958317131024883125807686408887438774558081842833672910781132124157063959681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2a593c4723996fd7
  have hBridge3 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge10 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (522958317131024883125807686408887438774558081842833672910781132124157063959681 : Int) * (26891607795715948321 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02AtanP4 * (q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F02AtanP4 * (q11EdgeS002G025082F02AtanDown ^ 2)) = q11EdgeS002G025082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02AtanDown ^ 2) 4 q11EdgeS002G025082F02AtanP4 q11EdgeS002G025082F02AtanP5 q11EdgeS002G025082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9818cff1da51e86f : q11EdgeS002G025082F02AtanP6 = N3.frac (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanP6_exact : (q11EdgeS002G025082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G025082F02AtanP6 = N3.frac (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9818cff1da51e86f
  have hBridge2 : q11EdgeS002G025082F02AtanP5 = N3.frac (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ac77942df7d2534a
  have hBridge3 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5185711889 : Int) * (5185711889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26891607795715948321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F02AtanDown ^ 2) = (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanDown) := pow_two q11EdgeS002G025082F02AtanDown
  have hBridge10 : (q11EdgeS002G025082F02AtanDown ^ 2) = N3.frac (26891607795715948321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14063189957795161912507876747587296250680828842633629119548399586171643943325240558795618223645601 : Int) * (26891607795715948321 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F02AtanP5 * (q11EdgeS002G025082F02AtanDown ^ 2)) = N3.frac (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F02AtanP5 * (q11EdgeS002G025082F02AtanDown ^ 2)) = q11EdgeS002G025082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F02AtanDown ^ 2) 5 q11EdgeS002G025082F02AtanP5 q11EdgeS002G025082F02AtanP6 q11EdgeS002G025082F02AtanP5_exact hBridge19
def q11EdgeS002G025082F02AtanSeries : QI := ⟨((10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Rat) / (45045 * 2 ^ 481)), ((10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G025082F02AtanShifted : QI := ⟨((10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Rat) / (45045 * 2 ^ 481)), ((10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G025082F02AtanPositive : QI := ⟨((8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G025082F02AtanValue : QI := ⟨((1685642801025 : Rat) / 1099511627776), ((1685642801027 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5296dbd7cc666daa : q11EdgeS002G025082F02AtanSeries.lo = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dfaa7f8b9d0c26e : q11EdgeS002G025082F02AtanSeries.hi = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanSeries_exact : atser q11EdgeS002G025082F02AtanRatio = q11EdgeS002G025082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082F02AtanRatio q11EdgeS002G025082F02AtanDown q11EdgeS002G025082F02AtanUp q11EdgeS002G025082F02AtanH0 q11EdgeS002G025082F02AtanP6 q11EdgeS002G025082F02AtanSeries
    q11EdgeS002G025082F02AtanDown_exact q11EdgeS002G025082F02AtanUp_exact q11EdgeS002G025082F02AtanH0_exact q11EdgeS002G025082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F02AtanDown = N3.frac (5185711889) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G025082F02AtanUp = N3.frac (41485695113) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082F02AtanH0 = N3.frac (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_404fdcaca123bd40
  have hBridge7 : q11EdgeS002G025082F02AtanP6 = N3.frac (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9818cff1da51e86f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5185711889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5185711889 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5185711889 : Int) * (8329053853282855513480198100961298413597293328338216799577397441013611210362358592940803441106147858920763425220837 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (43192073591090165516123463058230227512268323270983871470628040085542459864399762953494435877756262262997297603124056881431093 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanH0) = N3.frac (43192073591090165516123463058230227512268323270983871470628040085542459864399762953494435877756262262997297603124056881431093) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5185711889 : Int) * (378181788701678614337871433377500946554492916513231863677158649177545539436246260530191927969822921818435865534985921 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1961141797873580664628945755019178083656387503528950901284268864779177975693460590763207724324942358898580367288781835977314769 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanP6) = N3.frac (1961141797873580664628945755019178083656387503528950901284268864779177975693460590763207724324942358898580367288781835977314769) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1961141797873580664628945755019178083656387503528950901284268864779177975693460590763207724324942358898580367288781835977314769 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1961141797873580664628945755019178083656387503528950901284268864779177975693460590763207724324942358898580367288781835977314769 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanP6) / (13 : Rat)) = N3.frac (1961141797873580664628945755019178083656387503528950901284268864779177975693460590763207724324942358898580367288781835977314769) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43192073591090165516123463058230227512268323270983871470628040085542459864399762953494435877756262262997297603124056881431093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1961141797873580664628945755019178083656387503528950901284268864779177975693460590763207724324942358898580367288781835977314769 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanH0) - ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanP6) / (13 : Rat))) = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43192073591090165516123463058230227512268323270983871470628040085542459864399762953494435877756262262997297603124056881431093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1961141797873580664628945755019178083656387503528950901284268864779177975693460590763207724324942358898580367288781835977314769 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10606377633914574286941429486486848672953443839230274416774549395477030810817624093417465643329888370906902261272406760461671455278751328388155860441 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanH0) + ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanP6) / (13 : Rat))) = N3.frac (10606377633914574286941429486486848672953443839230274416774549395477030810817624093417465643329888370906902261272406760461671455278751328388155860441) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41485695113 : Int) * 137438953472 - (5185711889 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G025082F02AtanUp - q11EdgeS002G025082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10606377633914574286941429486486848672953443839230274416774549395477030810817624093417465643329888370906902261272406760461671455278751328388155860441 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanH0) + ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F02AtanUp - q11EdgeS002G025082F02AtanDown)) = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082F02AtanSeries.lo = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5296dbd7cc666daa
  have hBridge52 : q11EdgeS002G025082F02AtanSeries.hi = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1dfaa7f8b9d0c26e
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanH0) - ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanP6) / (13 : Rat))) = q11EdgeS002G025082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanH0) + ((q11EdgeS002G025082F02AtanDown * q11EdgeS002G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F02AtanUp - q11EdgeS002G025082F02AtanDown)) = q11EdgeS002G025082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f20166d01bf2f3fb : q11EdgeS002G025082F02AtanShifted.lo = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07c9b9ec113dd637 : q11EdgeS002G025082F02AtanShifted.hi = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanShifted_exact : atanS q11EdgeS002G025082F02AtanReduced = q11EdgeS002G025082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082F02AtanReduced q11EdgeS002G025082F02AtanRatio q11EdgeS002G025082F02AtanIndex q11EdgeS002G025082F02AtanSeries q11EdgeS002G025082F02AtanShifted
    q11EdgeS002G025082F02AtanIndex_exact q11EdgeS002G025082F02AtanRatio_exact q11EdgeS002G025082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F02AtanSeries.lo = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5296dbd7cc666daa
  have hBridge5 : q11EdgeS002G025082F02AtanSeries.hi = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1dfaa7f8b9d0c26e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082F02AtanSeries.lo) = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082F02AtanSeries.hi) = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082F02AtanShifted.lo = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f20166d01bf2f3fb
  have hBridge17 : q11EdgeS002G025082F02AtanShifted.hi = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07c9b9ec113dd637
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082F02AtanSeries.lo) = q11EdgeS002G025082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082F02AtanSeries.hi) = q11EdgeS002G025082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_886226ad09247cde : q11EdgeS002G025082F02AtanPositive.lo = N3.frac (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_838587161e911933 : q11EdgeS002G025082F02AtanPositive.hi = N3.frac (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F02AtanPositive_exact : atanP q11EdgeS002G025082F02AtanMagnitude = q11EdgeS002G025082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082F02AtanMagnitude q11EdgeS002G025082F02AtanReduced q11EdgeS002G025082F02AtanShifted q11EdgeS002G025082F02AtanPositive
    q11EdgeS002G025082F02AtanReduced_exact q11EdgeS002G025082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F02AtanMagnitude = N3.frac (24609265267979383399501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (24609265267979383399501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23680732590329383399500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082F02AtanShifted.lo = N3.frac (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f20166d01bf2f3fb
  have hBridge24 : q11EdgeS002G025082F02AtanShifted.hi = N3.frac (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07c9b9ec113dd637
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10606377634170359055190613958243054070815281059933085159682051286300309920365217036644559467206671776214726322293379790037876611411689345031600760281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F02AtanShifted.hi) = N3.frac (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10606377633914574273350716827222934667074849756947370297035783996021401064917640860497762271774206476917872731700556213294509509967493205065364511271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F02AtanShifted.lo) = N3.frac (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082F02AtanPositive.lo = N3.frac (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_886226ad09247cde
  have hBridge46 : q11EdgeS002G025082F02AtanPositive.hi = N3.frac (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_838587161e911933
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F02AtanShifted.hi) = q11EdgeS002G025082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F02AtanShifted.lo) = q11EdgeS002G025082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082F02AtanValue_exact : atanI q11EdgeS002G025082F02AtanArgument = q11EdgeS002G025082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082F02AtanArgument q11EdgeS002G025082F02AtanMagnitude q11EdgeS002G025082F02AtanPositive q11EdgeS002G025082F02AtanValue
    q11EdgeS002G025082F02AtanMagnitude_exact q11EdgeS002G025082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F02AtanArgument = N3.frac (24609265267979383399501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (24609265267979383399501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24609265267979383399501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F02AtanPositive.lo = N3.frac (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_886226ad09247cde
  have hBridge10 : q11EdgeS002G025082F02AtanPositive.hi = N3.frac (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_838587161e911933
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1685642801025 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 292366182824456520787834009743945775356278657173994734479559097252296582046952249502693498510831321660788683828301445043081532258423764287060537393967892858404864 rfl
  have hInt13 : (8223757805082316193562361501525252614978479907694020520527499319066350095611363126095157228812459724673633966664637389503438094898356545699902556239246933307544139 : Int) * 1099511627776 < ((1685642801025 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5071829200208680612336862615623530735357130893925539318958655214207239778698910419805747221570307130521767625389676510901950742539913821605496262606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G025082F02AtanPositive.lo) = N3.frac (1685642801025) 1099511627776 := root129_rdn_cert (1685642801025 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1685642801027 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 292366497332334855330533969255825122553688824677636277273258114443684886065239271959820516883024143431514422527719661682226170406847263454580443411404597911093247 rfl
  have hInt17 : (8223757805087194901128548192151586959925651534264646715005929558241046924650976533775860313666277258603078193401045118369105650565620220497904623607844639303413173 : Int) * 1099511627776 ≤ (1685642801027 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5071828885700802277794162656111651388159720726421897776164956197015851474680623397348620203198114308751041886690258294262806104391490322437976356588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G025082F02AtanPositive.hi) = N3.frac (1685642801027) 1099511627776 := root129_rup_cert (1685642801027 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082F02AtanValue.lo = N3.frac (1685642801025) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082F02AtanValue.hi = N3.frac (1685642801027) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685642801025 : Int) * 1099511627776 = (1685642801025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082F02AtanPositive.lo) = q11EdgeS002G025082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685642801027 : Int) * 1099511627776 = (1685642801027 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082F02AtanPositive.hi) = q11EdgeS002G025082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082F02 : EV := ⟨⟨((867847477389 : Rat) / 274877906944), ((1735694954845 : Rat) / 549755813888)⟩, ⟨((1745850310787 : Rat) / 1099511627776), ((872925155407 : Rat) / 549755813888)⟩, ⟨((1685642801025 : Rat) / 1099511627776), ((1685642801027 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082F02AtU_exact : edge q11EdgeS002G025082F02U q11EdgeS002G025082Y = q11EdgeS002G025082F02 := by
  refine q11Edge082_exact q11EdgeS002G025082F02U q11EdgeS002G025082Y q11EdgeS002G025082F02LogArgument q11EdgeS002G025082F02AtanArgument q11EdgeS002G025082F02LogValue q11EdgeS002G025082F02AtanValue q11EdgeS002G025082F02
    q11EdgeS002G025082F02LogArgument_exact q11EdgeS002G025082F02AtanArgument_exact q11EdgeS002G025082F02LogValue_exact q11EdgeS002G025082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F02U = N3.frac (24609265267979383399501) (5032881635875131245000) := rfl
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
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (24609265267979383399501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24609265267979383399501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082F02LogValue.lo = N3.frac (1745850310787) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G025082F02LogValue.hi = N3.frac (872925155407) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1745850310787 : Int) * (1099511627776 : Int) = (1745850310787 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.lo) = N3.frac (1745850310787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (872925155407 : Int) * (549755813888 : Int) = (872925155407 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.hi) = N3.frac (872925155407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082F02AtanValue.lo = N3.frac (1685642801025) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082F02AtanValue.hi = N3.frac (1685642801027) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1745850310787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (646338683011 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.lo) - (1 : Rat)) = N3.frac (646338683011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24609265267979383399501 : Int) * (646338683011 : Int) * (5533711879865003273467587461120000 : Int) = (15905920103174138655533312414577511 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.lo) - (1 : Rat))) = N3.frac (15905920103174138655533312414577511) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1685642801025 : Int) * (37757313590781954649751552 : Int) = (10679410641356368822265625 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.lo) = N3.frac (10679410641356368822265625) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15905920103174138655533312414577511 : Int) * 37757313590781954649751552 + (10679410641356368822265625 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (17471094526771328070124562414577511 : Int) * 5533711879865003273467587461120000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.lo)) = N3.frac (17471094526771328070124562414577511) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((872925155407 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323169341519 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.hi) - (1 : Rat)) = N3.frac (323169341519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24609265267979383399501 : Int) * (323169341519 : Int) * (2766855939932501636733793730560000 : Int) = (7952960051919294408884377883182019 : Int) * 5032881635875131245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.hi) - (1 : Rat))) = N3.frac (7952960051919294408884377883182019) (2766855939932501636733793730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1685642801027 : Int) * (37757313590781954649751552 : Int) = (10679410641369039846796875 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.hi) = N3.frac (10679410641369039846796875) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7952960051919294408884377883182019 : Int) * 37757313590781954649751552 + (10679410641369039846796875 : Int) * 2766855939932501636733793730560000) * (2766855939932501636733793730560000 : Int) = (8735547263718817648857652883182019 : Int) * 2766855939932501636733793730560000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.hi)) = N3.frac (8735547263718817648857652883182019) (2766855939932501636733793730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3471389909556 : Int) * 5533711879865003273467587461120000 ≤ (17471094526771328070124562414577511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5170885135685924376951604469825536 rfl
  have hInt80 : (17471094526771328070124562414577511 : Int) * 1099511627776 < ((3471389909556 : Int)+1) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362826744179078896515982991294463 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.lo))) = N3.frac (3471389909556) 1099511627776 := root129_rdn_cert (3471389909556 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2766855939932501636733793730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3471389909690 : Int)-1) * 2766855939932501636733793730560000 < (8735547263718817648857652883182019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899874760426205239208485788319743 rfl
  have hInt84 : (8735547263718817648857652883182019 : Int) * 1099511627776 ≤ (3471389909690 : Int) * 2766855939932501636733793730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1866981179506296397525307942240256 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.hi))) = N3.frac (3471389909690) 1099511627776 := root129_rup_cert (3471389909690 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082F02.g.lo = N3.frac (867847477389) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3471389909556 : Int) * 274877906944 = (867847477389 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.lo))) = q11EdgeS002G025082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082F02.g.hi = N3.frac (1735694954845) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3471389909690 : Int) * 549755813888 = (1735694954845 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F02AtanValue.hi))) = q11EdgeS002G025082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082F02.l.lo = N3.frac (1745850310787) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1745850310787 : Int) * 1099511627776 = (1745850310787 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.lo) = q11EdgeS002G025082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082F02.l.hi = N3.frac (872925155407) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (872925155407 : Int) * 549755813888 = (872925155407 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F02LogValue.hi) = q11EdgeS002G025082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082F02.a.lo = N3.frac (1685642801025) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685642801025 : Int) * 1099511627776 = (1685642801025 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082F02AtanValue.lo = q11EdgeS002G025082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082F02.a.hi = N3.frac (1685642801027) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685642801027 : Int) * 1099511627776 = (1685642801027 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082F02AtanValue.hi = q11EdgeS002G025082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082F02_exact : edge (q11EdgeS002G025082X + frequencyEdge 2) q11EdgeS002G025082Y = q11EdgeS002G025082F02 := by
  rw [q11EdgeS002G025082F02U_exact]
  exact q11EdgeS002G025082F02AtU_exact

end Li2Lean.P0.Q11Data
end
