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
def q11EdgeS002G025082P02U : Rat := ((9510620360353989664501 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082P02LogArgument : Rat := ((91314072572243731030513368363293530539579001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082P02AtanArgument : Rat := ((9510620360353989664501 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082P02U_exact : q11EdgeS002G025082X - pinnedEdge 2 = q11EdgeS002G025082P02U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (16 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (9510620360353989664501 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 2) = N3.frac (9510620360353989664501) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P02U = N3.frac (9510620360353989664501) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9510620360353989664501 : Int) * 5032881635875131245000 = (9510620360353989664501 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 2) = q11EdgeS002G025082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P02LogArgument_exact : q11EdgeS002G025082P02U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P02LogArgument := by
  have hBridge1 : q11EdgeS002G025082P02U = N3.frac (9510620360353989664501) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9510620360353989664501 : Int) * (9510620360353989664501 : Int) * (25329897560729137168116225845975250025000000 : Int) = (90451899638779852220990868363293530539579001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082P02U * q11EdgeS002G025082P02U) = N3.frac (90451899638779852220990868363293530539579001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02U ^ 2) = (q11EdgeS002G025082P02U * q11EdgeS002G025082P02U) := pow_two q11EdgeS002G025082P02U
  have hBridge8 : (q11EdgeS002G025082P02U ^ 2) = N3.frac (90451899638779852220990868363293530539579001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90451899638779852220990868363293530539579001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (91314072572243731030513368363293530539579001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P02U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (91314072572243731030513368363293530539579001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P02LogArgument = N3.frac (91314072572243731030513368363293530539579001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91314072572243731030513368363293530539579001 : Int) * 25329897560729137168116225845975250025000000 = (91314072572243731030513368363293530539579001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082P02U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P02AtanArgument_exact : q11EdgeS002G025082P02U / q11EdgeS002G025082Y = q11EdgeS002G025082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P02U = N3.frac (9510620360353989664501) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9510620360353989664501 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (9510620360353989664501 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P02U / q11EdgeS002G025082Y) = N3.frac (9510620360353989664501) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P02AtanArgument = N3.frac (9510620360353989664501) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9510620360353989664501 : Int) * 928532677650000000000 = (9510620360353989664501 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P02U / q11EdgeS002G025082Y) = q11EdgeS002G025082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P02LogK : Int := 2
def q11EdgeS002G025082P02LogDown : Rat := ((495466297939 : Rat) / 549755813888)
def q11EdgeS002G025082P02LogUp : Rat := ((990932595879 : Rat) / 1099511627776)
def q11EdgeS002G025082P02LogY : Rat := ((-54289515949 : Rat) / 1045222111827)
theorem q11EdgeS002G025082P02LogK_exact : logRed q11EdgeS002G025082P02LogArgument = q11EdgeS002G025082P02LogK := by
  have hBridge1 : q11EdgeS002G025082P02LogArgument = N3.frac (91314072572243731030513368363293530539579001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2094115718842845457523342138012550573578999 : Int) * 91314072572243731030513368363293530539579001 + (7549269959210505612247378287447733890898131 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P02LogArgument.num = (91314072572243731030513368363293530539579001 : Int) ∧ q11EdgeS002G025082P02LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (-2094115718842845457523342138012550573578999) (7549269959210505612247378287447733890898131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91314072572243731030513368363293530539579001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91314072572243731030513368363293530539579001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91314072572243731030513368363293530539579001 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91314072572243731030513368363293530539579001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (91314072572243731030513368363293530539579001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P02LogArgument / pow2z (2 : Int)) = N3.frac (91314072572243731030513368363293530539579001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101319590242916548672464903383901000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101319590242916548672464903383901000099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91314072572243731030513368363293530539579001 : Int) * 3 ≤ (4 : Int) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131336143254935001598319508445723408781262997 rfl
  have hBridge42 : (q11EdgeS002G025082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101319590242916548672464903383901000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101319590242916548672464903383901000099999999 rfl
  have hInt45 : (2 : Int) * 101319590242916548672464903383901000100000000 ≤ (91314072572243731030513368363293530539579001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71303037230898095746610298322078591418737003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91314072572243731030513368363293530539579001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G025082P02LogDown_exact : rdn (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK) = q11EdgeS002G025082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogArgument = N3.frac (91314072572243731030513368363293530539579001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91314072572243731030513368363293530539579001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (91314072572243731030513368363293530539579001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK) = N3.frac (91314072572243731030513368363293530539579001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101319590242916548672464903383901000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990932595878 : Int) * 101319590242916548672464903383901000100000000 ≤ (91314072572243731030513368363293530539579001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54923884241094082996086268809137395457931776 rfl
  have hInt18 : (91314072572243731030513368363293530539579001 : Int) * 1099511627776 < ((990932595878 : Int)+1) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46395706001822465676378634574763604642068223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK)) = N3.frac (990932595878) 1099511627776 := root129_rdn_cert (990932595878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P02LogDown = N3.frac (495466297939) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990932595878 : Int) * 549755813888 = (495466297939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK)) = q11EdgeS002G025082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P02LogUp_exact : rup (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK) = q11EdgeS002G025082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogArgument = N3.frac (91314072572243731030513368363293530539579001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91314072572243731030513368363293530539579001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (91314072572243731030513368363293530539579001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK) = N3.frac (91314072572243731030513368363293530539579001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101319590242916548672464903383901000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990932595879 : Int)-1) * 101319590242916548672464903383901000100000000 < (91314072572243731030513368363293530539579001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54923884241094082996086268809137395457931775 rfl
  have hInt18 : (91314072572243731030513368363293530539579001 : Int) * 1099511627776 ≤ (990932595879 : Int) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46395706001822465676378634574763604642068224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK)) = N3.frac (990932595879) 1099511627776 := root129_rup_cert (990932595879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P02LogUp = N3.frac (990932595879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990932595879 : Int) * 1099511627776 = (990932595879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P02LogArgument / pow2z q11EdgeS002G025082P02LogK)) = q11EdgeS002G025082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P02LogY_exact : logCoordinate q11EdgeS002G025082P02LogDown = q11EdgeS002G025082P02LogY := by
  have hBridge1 : q11EdgeS002G025082P02LogDown = N3.frac (495466297939) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((495466297939 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-54289515949 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P02LogDown - (1 : Rat)) = N3.frac (-54289515949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((495466297939 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1045222111827 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P02LogDown + (1 : Rat)) = N3.frac (1045222111827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54289515949 : Int) * 549755813888 * (1045222111827 : Int) = (-54289515949 : Int) * 549755813888 * (1045222111827 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P02LogDown - (1 : Rat)) / (q11EdgeS002G025082P02LogDown + (1 : Rat))) = N3.frac (-54289515949) (1045222111827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P02LogDown = ((q11EdgeS002G025082P02LogDown - (1 : Rat)) / (q11EdgeS002G025082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P02LogDown = N3.frac (-54289515949) (1045222111827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt23 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54289515949 : Int) * 1045222111827 = (-54289515949 : Int) * 1045222111827 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P02LogDown = q11EdgeS002G025082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P02LogH0 : Rat := ((599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188 : Rat) / 599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865)
def q11EdgeS002G025082P02LogH1 : Rat := ((183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523 : Rat) / 548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185)
def q11EdgeS002G025082P02LogH2 : Rat := ((100595859079850415833062438741009187206831320251760538470395185414450303328 : Rat) / 502009876848863918848136217478901008224980428765604437353700236831071894265)
def q11EdgeS002G025082P02LogH3 : Rat := ((13156469957268716148788998370665586130062172297895 : Rat) / 91902024821076221301936475907663148771224566736157)
def q11EdgeS002G025082P02LogH4 : Rat := ((1338212006383424572710292 : Rat) / 12017381893573030626057219)
def q11EdgeS002G025082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P02LogP1 : Rat := ((2947351541976725370601 : Rat) / 1092489263052093693277929)
def q11EdgeS002G025082P02LogP2 : Rat := ((8686881111992580734303299341857660795101201 : Rat) / 1193532789884106770155019167631988945080838529041)
def q11EdgeS002G025082P02LogP3 : Rat := ((25603292440399823581293521279883265110309773150186909872025191801 : Rat) / 1303921758048997191813340824620522099285663451339232304814805809950836089)
def q11EdgeS002G025082P02LogP4 : Rat := ((75461903453893455985908898109634167346037306842449059575370110622670706285239831642401 : Rat) / 1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681)
def q11EdgeS002G025082P02LogP5 : Rat := ((222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001 : Rat) / 1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649)
def q11EdgeS002G025082P02LogP6 : Rat := ((655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601 : Rat) / 1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921)
theorem q11EdgeS002G025082P02LogH6_exact : hsum (q11EdgeS002G025082P02LogY ^ 2) 6 0 = q11EdgeS002G025082P02LogH6 := by
  have hBridge1 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt2 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge6 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge8 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P02LogH5_exact : hsum (q11EdgeS002G025082P02LogY ^ 2) 5 1 = q11EdgeS002G025082P02LogH5 := by
  have hBridge1 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt2 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge6 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge8 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2947351541976725370601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1092489263052093693277929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH6)) = q11EdgeS002G025082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 5 0 q11EdgeS002G025082P02LogH6 q11EdgeS002G025082P02LogH5 q11EdgeS002G025082P02LogH6_exact hBridge32
theorem q11EdgeS002G025082P02LogH4_exact : hsum (q11EdgeS002G025082P02LogY ^ 2) 4 2 = q11EdgeS002G025082P02LogH4 := by
  have hBridge1 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt2 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge6 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge8 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogH4 = N3.frac (1338212006383424572710292) (12017381893573030626057219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12017381893573030626057219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2947351541976725370601 : Int) * (1 : Int) * (12017381893573030626057219 : Int) = (2947351541976725370601 : Int) * 1092489263052093693277929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH5) = N3.frac (2947351541976725370601) (12017381893573030626057219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12017381893573030626057219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12017381893573030626057219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12017381893573030626057219 + (2947351541976725370601 : Int) * 9) * (12017381893573030626057219 : Int) = (1338212006383424572710292 : Int) * 9 * 12017381893573030626057219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH5)) = N3.frac (1338212006383424572710292) (12017381893573030626057219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12017381893573030626057219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12017381893573030626057219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1338212006383424572710292 : Int) * 12017381893573030626057219 = (1338212006383424572710292 : Int) * 12017381893573030626057219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH5)) = q11EdgeS002G025082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 4 1 q11EdgeS002G025082P02LogH5 q11EdgeS002G025082P02LogH4 q11EdgeS002G025082P02LogH5_exact hBridge32
theorem q11EdgeS002G025082P02LogH3_exact : hsum (q11EdgeS002G025082P02LogY ^ 2) 3 3 = q11EdgeS002G025082P02LogH3 := by
  have hBridge1 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt2 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge6 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge8 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogH3 = N3.frac (13156469957268716148788998370665586130062172297895) (91902024821076221301936475907663148771224566736157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P02LogH4 = N3.frac (1338212006383424572710292) (12017381893573030626057219) := rfl
  have hInt19 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12017381893573030626057219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13128860688725174471705210843951878395889223819451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2947351541976725370601 : Int) * (1338212006383424572710292 : Int) * (13128860688725174471705210843951878395889223819451 : Int) = (3944181220505953869112503816243962024706925492 : Int) * 1092489263052093693277929 * 12017381893573030626057219 := rfl
  have hBridge23 : ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH4) = N3.frac (3944181220505953869112503816243962024706925492) (13128860688725174471705210843951878395889223819451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13128860688725174471705210843951878395889223819451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91902024821076221301936475907663148771224566736157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13128860688725174471705210843951878395889223819451 + (3944181220505953869112503816243962024706925492 : Int) * 7) * (91902024821076221301936475907663148771224566736157 : Int) = (13156469957268716148788998370665586130062172297895 : Int) * 7 * 13128860688725174471705210843951878395889223819451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH4)) = N3.frac (13156469957268716148788998370665586130062172297895) (91902024821076221301936475907663148771224566736157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91902024821076221301936475907663148771224566736157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91902024821076221301936475907663148771224566736157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13156469957268716148788998370665586130062172297895 : Int) * 91902024821076221301936475907663148771224566736157 = (13156469957268716148788998370665586130062172297895 : Int) * 91902024821076221301936475907663148771224566736157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH4)) = q11EdgeS002G025082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 3 2 q11EdgeS002G025082P02LogH4 q11EdgeS002G025082P02LogH3 q11EdgeS002G025082P02LogH4_exact hBridge32
theorem q11EdgeS002G025082P02LogH2_exact : hsum (q11EdgeS002G025082P02LogY ^ 2) 2 4 = q11EdgeS002G025082P02LogH2 := by
  have hBridge1 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt2 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge6 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge8 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogH2 = N3.frac (100595859079850415833062438741009187206831320251760538470395185414450303328) (502009876848863918848136217478901008224980428765604437353700236831071894265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P02LogH3 = N3.frac (13156469957268716148788998370665586130062172297895) (91902024821076221301936475907663148771224566736157) := rfl
  have hInt19 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91902024821076221301936475907663148771224566736157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100401975369772783769627243495780201644996085753120887470740047366214378853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2947351541976725370601 : Int) * (13156469957268716148788998370665586130062172297895 : Int) * (100401975369772783769627243495780201644996085753120887470740047366214378853 : Int) = (38776742015526412687039049045797112367046899727930199931027609647184895 : Int) * 1092489263052093693277929 * 91902024821076221301936475907663148771224566736157 := rfl
  have hBridge23 : ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH3) = N3.frac (38776742015526412687039049045797112367046899727930199931027609647184895) (100401975369772783769627243495780201644996085753120887470740047366214378853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100401975369772783769627243495780201644996085753120887470740047366214378853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502009876848863918848136217478901008224980428765604437353700236831071894265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100401975369772783769627243495780201644996085753120887470740047366214378853 + (38776742015526412687039049045797112367046899727930199931027609647184895 : Int) * 5) * (502009876848863918848136217478901008224980428765604437353700236831071894265 : Int) = (100595859079850415833062438741009187206831320251760538470395185414450303328 : Int) * 5 * 100401975369772783769627243495780201644996085753120887470740047366214378853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH3)) = N3.frac (100595859079850415833062438741009187206831320251760538470395185414450303328) (502009876848863918848136217478901008224980428765604437353700236831071894265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502009876848863918848136217478901008224980428765604437353700236831071894265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502009876848863918848136217478901008224980428765604437353700236831071894265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100595859079850415833062438741009187206831320251760538470395185414450303328 : Int) * 502009876848863918848136217478901008224980428765604437353700236831071894265 = (100595859079850415833062438741009187206831320251760538470395185414450303328 : Int) * 502009876848863918848136217478901008224980428765604437353700236831071894265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH3)) = q11EdgeS002G025082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 2 3 q11EdgeS002G025082P02LogH3 q11EdgeS002G025082P02LogH2 q11EdgeS002G025082P02LogH3_exact hBridge32
theorem q11EdgeS002G025082P02LogH1_exact : hsum (q11EdgeS002G025082P02LogY ^ 2) 1 5 = q11EdgeS002G025082P02LogH1 := by
  have hBridge1 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt2 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge6 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge8 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogH1 = N3.frac (183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523) (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P02LogH2 = N3.frac (100595859079850415833062438741009187206831320251760538470395185414450303328) (502009876848863918848136217478901008224980428765604437353700236831071894265) := rfl
  have hInt19 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502009876848863918848136217478901008224980428765604437353700236831071894265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2947351541976725370601 : Int) * (100595859079850415833062438741009187206831320251760538470395185414450303328 : Int) * (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) = (296491360375470492895760245828723396437296835702429040335503961170464880322553310746737663660128 : Int) * 1092489263052093693277929 * 502009876848863918848136217478901008224980428765604437353700236831071894265 := rfl
  have hBridge23 : ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH2) = N3.frac (296491360375470492895760245828723396437296835702429040335503961170464880322553310746737663660128) (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 + (296491360375470492895760245828723396437296835702429040335503961170464880322553310746737663660128 : Int) * 3) * (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) = (183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523 : Int) * 3 * 548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH2)) = N3.frac (183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523) (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523 : Int) * 548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 = (183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523 : Int) * 548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH2)) = q11EdgeS002G025082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 1 4 q11EdgeS002G025082P02LogH2 q11EdgeS002G025082P02LogH1 q11EdgeS002G025082P02LogH2_exact hBridge32
theorem q11EdgeS002G025082P02LogH0_exact : hsum (q11EdgeS002G025082P02LogY ^ 2) 0 6 = q11EdgeS002G025082P02LogH0 := by
  have hBridge1 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt2 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge6 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge8 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P02LogH0 = N3.frac (599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188) (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P02LogH1 = N3.frac (183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523) (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185) := rfl
  have hInt19 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2947351541976725370601 : Int) * (183109958161538021705145017781532690850682817068740854112388168682450550709111047290077521379052523 : Int) * (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) = (539689417538702756948812444660982927161752854114704395753172055381740179250331303996746887657675102602962519125419076323 : Int) * 1092489263052093693277929 * 548440400403487653636747772607111902362736560699115275216157994163840257486365481937992351146177185 := rfl
  have hBridge23 : ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH1) = N3.frac (539689417538702756948812444660982927161752854114704395753172055381740179250331303996746887657675102602962519125419076323) (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 + (539689417538702756948812444660982927161752854114704395753172055381740179250331303996746887657675102602962519125419076323 : Int) * 1) * (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) = (599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188 : Int) * 1 * 599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH1)) = N3.frac (599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188) (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188 : Int) * 599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 = (599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188 : Int) * 599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P02LogY ^ 2) * q11EdgeS002G025082P02LogH1)) = q11EdgeS002G025082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 0 5 q11EdgeS002G025082P02LogH1 q11EdgeS002G025082P02LogH0 q11EdgeS002G025082P02LogH1_exact hBridge32
theorem q11EdgeS002G025082P02LogP0_exact : (q11EdgeS002G025082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P02LogP0 := by
  have hBridge1 : q11EdgeS002G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P02LogP1_exact : (q11EdgeS002G025082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P02LogP1 := by
  have hBridge1 : q11EdgeS002G025082P02LogP1 = N3.frac (2947351541976725370601) (1092489263052093693277929) := rfl
  have hBridge2 : q11EdgeS002G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt4 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge8 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge10 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2947351541976725370601 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1 * 1092489263052093693277929 := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogP0 * (q11EdgeS002G025082P02LogY ^ 2)) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2947351541976725370601 : Int) * 1092489263052093693277929 = (2947351541976725370601 : Int) * 1092489263052093693277929 := rfl
  have hBridge19 : (q11EdgeS002G025082P02LogP0 * (q11EdgeS002G025082P02LogY ^ 2)) = q11EdgeS002G025082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 0 q11EdgeS002G025082P02LogP0 q11EdgeS002G025082P02LogP1 q11EdgeS002G025082P02LogP0_exact hBridge19
theorem q11EdgeS002G025082P02LogP2_exact : (q11EdgeS002G025082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P02LogP2 := by
  have hBridge1 : q11EdgeS002G025082P02LogP2 = N3.frac (8686881111992580734303299341857660795101201) (1193532789884106770155019167631988945080838529041) := rfl
  have hBridge2 : q11EdgeS002G025082P02LogP1 = N3.frac (2947351541976725370601) (1092489263052093693277929) := rfl
  have hBridge3 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt4 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge8 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge10 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge9.trans hBridge8
  have hInt11 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193532789884106770155019167631988945080838529041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2947351541976725370601 : Int) * (2947351541976725370601 : Int) * (1193532789884106770155019167631988945080838529041 : Int) = (8686881111992580734303299341857660795101201 : Int) * 1092489263052093693277929 * 1092489263052093693277929 := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogP1 * (q11EdgeS002G025082P02LogY ^ 2)) = N3.frac (8686881111992580734303299341857660795101201) (1193532789884106770155019167631988945080838529041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193532789884106770155019167631988945080838529041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193532789884106770155019167631988945080838529041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8686881111992580734303299341857660795101201 : Int) * 1193532789884106770155019167631988945080838529041 = (8686881111992580734303299341857660795101201 : Int) * 1193532789884106770155019167631988945080838529041 := rfl
  have hBridge19 : (q11EdgeS002G025082P02LogP1 * (q11EdgeS002G025082P02LogY ^ 2)) = q11EdgeS002G025082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 1 q11EdgeS002G025082P02LogP1 q11EdgeS002G025082P02LogP2 q11EdgeS002G025082P02LogP1_exact hBridge19
theorem q11EdgeS002G025082P02LogP3_exact : (q11EdgeS002G025082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P02LogP3 := by
  have hBridge1 : q11EdgeS002G025082P02LogP3 = N3.frac (25603292440399823581293521279883265110309773150186909872025191801) (1303921758048997191813340824620522099285663451339232304814805809950836089) := rfl
  have hBridge2 : q11EdgeS002G025082P02LogP2 = N3.frac (8686881111992580734303299341857660795101201) (1193532789884106770155019167631988945080838529041) := rfl
  have hBridge3 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt4 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge8 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge10 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge9.trans hBridge8
  have hInt11 : (1193532789884106770155019167631988945080838529041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1303921758048997191813340824620522099285663451339232304814805809950836089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8686881111992580734303299341857660795101201 : Int) * (2947351541976725370601 : Int) * (1303921758048997191813340824620522099285663451339232304814805809950836089 : Int) = (25603292440399823581293521279883265110309773150186909872025191801 : Int) * 1193532789884106770155019167631988945080838529041 * 1092489263052093693277929 := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogP2 * (q11EdgeS002G025082P02LogY ^ 2)) = N3.frac (25603292440399823581293521279883265110309773150186909872025191801) (1303921758048997191813340824620522099285663451339232304814805809950836089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1303921758048997191813340824620522099285663451339232304814805809950836089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1303921758048997191813340824620522099285663451339232304814805809950836089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25603292440399823581293521279883265110309773150186909872025191801 : Int) * 1303921758048997191813340824620522099285663451339232304814805809950836089 = (25603292440399823581293521279883265110309773150186909872025191801 : Int) * 1303921758048997191813340824620522099285663451339232304814805809950836089 := rfl
  have hBridge19 : (q11EdgeS002G025082P02LogP2 * (q11EdgeS002G025082P02LogY ^ 2)) = q11EdgeS002G025082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 2 q11EdgeS002G025082P02LogP2 q11EdgeS002G025082P02LogP3 q11EdgeS002G025082P02LogP2_exact hBridge19
theorem q11EdgeS002G025082P02LogP4_exact : (q11EdgeS002G025082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P02LogP4 := by
  have hBridge1 : q11EdgeS002G025082P02LogP4 = N3.frac (75461903453893455985908898109634167346037306842449059575370110622670706285239831642401) (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681) := rfl
  have hBridge2 : q11EdgeS002G025082P02LogP3 = N3.frac (25603292440399823581293521279883265110309773150186909872025191801) (1303921758048997191813340824620522099285663451339232304814805809950836089) := rfl
  have hBridge3 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt4 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge8 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge10 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge9.trans hBridge8
  have hInt11 : (1303921758048997191813340824620522099285663451339232304814805809950836089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25603292440399823581293521279883265110309773150186909872025191801 : Int) * (2947351541976725370601 : Int) * (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 : Int) = (75461903453893455985908898109634167346037306842449059575370110622670706285239831642401 : Int) * 1303921758048997191813340824620522099285663451339232304814805809950836089 * 1092489263052093693277929 := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogP3 * (q11EdgeS002G025082P02LogY ^ 2)) = N3.frac (75461903453893455985908898109634167346037306842449059575370110622670706285239831642401) (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75461903453893455985908898109634167346037306842449059575370110622670706285239831642401 : Int) * 1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 = (75461903453893455985908898109634167346037306842449059575370110622670706285239831642401 : Int) * 1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 := rfl
  have hBridge19 : (q11EdgeS002G025082P02LogP3 * (q11EdgeS002G025082P02LogY ^ 2)) = q11EdgeS002G025082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 3 q11EdgeS002G025082P02LogP3 q11EdgeS002G025082P02LogP4 q11EdgeS002G025082P02LogP3_exact hBridge19
theorem q11EdgeS002G025082P02LogP5_exact : (q11EdgeS002G025082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P02LogP5 := by
  have hBridge1 : q11EdgeS002G025082P02LogP5 = N3.frac (222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001) (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649) := rfl
  have hBridge2 : q11EdgeS002G025082P02LogP4 = N3.frac (75461903453893455985908898109634167346037306842449059575370110622670706285239831642401) (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681) := rfl
  have hBridge3 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt4 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge8 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge10 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge9.trans hBridge8
  have hInt11 : (1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75461903453893455985908898109634167346037306842449059575370110622670706285239831642401 : Int) * (2947351541976725370601 : Int) * (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 : Int) = (222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001 : Int) * 1424520520528539360095448760018472473669445612205494221340670114711273396068481771267512600379681 * 1092489263052093693277929 := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogP4 * (q11EdgeS002G025082P02LogY ^ 2)) = N3.frac (222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001) (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001 : Int) * 1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 = (222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001 : Int) * 1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 := rfl
  have hBridge19 : (q11EdgeS002G025082P02LogP4 * (q11EdgeS002G025082P02LogY ^ 2)) = q11EdgeS002G025082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 4 q11EdgeS002G025082P02LogP4 q11EdgeS002G025082P02LogP5 q11EdgeS002G025082P02LogP4_exact hBridge19
theorem q11EdgeS002G025082P02LogP6_exact : (q11EdgeS002G025082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P02LogP6 := by
  have hBridge1 : q11EdgeS002G025082P02LogP6 = N3.frac (655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601) (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921) := rfl
  have hBridge2 : q11EdgeS002G025082P02LogP5 = N3.frac (222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001) (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649) := rfl
  have hBridge3 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hInt4 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge8 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge10 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge9.trans hBridge8
  have hInt11 : (1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222412757505331655567145232843247800413550916995172421087930912021286274695026415814648442867031963230453001 : Int) * (2947351541976725370601 : Int) * (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 : Int) = (655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601 : Int) * 1556273373674808871041697916400050033358520500292424905760132983981500251075397712066427816696434308349522294962857360649 * 1092489263052093693277929 := rfl
  have hBridge15 : (q11EdgeS002G025082P02LogP5 * (q11EdgeS002G025082P02LogY ^ 2)) = N3.frac (655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601) (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601 : Int) * 1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 = (655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601 : Int) * 1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 := rfl
  have hBridge19 : (q11EdgeS002G025082P02LogP5 * (q11EdgeS002G025082P02LogY ^ 2)) = q11EdgeS002G025082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02LogY ^ 2) 5 q11EdgeS002G025082P02LogP5 q11EdgeS002G025082P02LogP6 q11EdgeS002G025082P02LogP5_exact hBridge19
def q11EdgeS002G025082P02LogPositive : QI := ⟨((176240648917 : Rat) / 137438953472), ((704962595669 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P02LogPositive_exact : logPos q11EdgeS002G025082P02LogArgument q11EdgeS002G025082P02LogK = q11EdgeS002G025082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P02LogArgument q11EdgeS002G025082P02LogK q11EdgeS002G025082P02LogDown q11EdgeS002G025082P02LogUp q11EdgeS002G025082P02LogY q11EdgeS002G025082P02LogH0 q11EdgeS002G025082P02LogP6 q11EdgeS002G025082P02LogPositive
    q11EdgeS002G025082P02LogDown_exact q11EdgeS002G025082P02LogUp_exact q11EdgeS002G025082P02LogY_exact q11EdgeS002G025082P02LogH0_exact q11EdgeS002G025082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P02LogDown = N3.frac (495466297939) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P02LogUp = N3.frac (990932595879) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P02LogY = N3.frac (-54289515949) (1045222111827) := rfl
  have hBridge7 : q11EdgeS002G025082P02LogH0 = N3.frac (599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188) (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865) := rfl
  have hBridge8 : q11EdgeS002G025082P02LogP6 = N3.frac (655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601) (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (495466297939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495466297938 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1045222111827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045222111826 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54289515949 : Int) * 1 < (0 : Int) * 1045222111827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54289515948 rfl
  have hBridge16 : q11EdgeS002G025082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082P02LogY) = N3.frac (54289515949) (1045222111827) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54289515949) (1045222111827))
  have hInt18 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54289515949 : Int) * (599704938282340118108002510258680245770192145466698293113404370888259336843278450449571456315784883817169046079825502926188 : Int) * (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 : Int) = (-32557690811573164507066945985220657318432086270108845032351243459024466564401328749130015797870960230445310927179802568248229595772412 : Int) * 1045222111827 * 599165248864801415351053697814019262843030392612583588717651198832877596664028119145574709428127208714566083560700083849865 := rfl
  have hBridge22 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0) = N3.frac (-32557690811573164507066945985220657318432086270108845032351243459024466564401328749130015797870960230445310927179802568248229595772412) (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32557690811573164507066945985220657318432086270108845032351243459024466564401328749130015797870960230445310927179802568248229595772412 : Int) * (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 : Int) = (-65115381623146329014133891970441314636864172540217690064702486918048933128802657498260031595741920460890621854359605136496459191544824 : Int) * 1 * 626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) = N3.frac (-65115381623146329014133891970441314636864172540217690064702486918048933128802657498260031595741920460890621854359605136496459191544824) (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1777099126096448087379264200748148266046997327158171292468209625527472508505441237897915038407096270481489099378688184574491515422833100042561413063791997667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54289515949 : Int) * (655528583788634753752692136508587028382151377287088125318707242362477274176810174339225222695444342607360359876601353570837623601 : Int) * (1777099126096448087379264200748148266046997327158171292468209625527472508505441237897915038407096270481489099378688184574491515422833100042561413063791997667 : Int) = (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349 : Int) * 1045222111827 * 1700211951113587572975029876590315030282407407964430601374472375843935675871390395751277004051811709263238898146491292325276131352171270144815921 := rfl
  have hBridge32 : ((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) = N3.frac (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349) (1777099126096448087379264200748148266046997327158171292468209625527472508505441237897915038407096270481489099378688184574491515422833100042561413063791997667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1045222111827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54289515949 : Int) * (-54289515949 : Int) * (1092489263052093693277929 : Int) = (2947351541976725370601 : Int) * 1045222111827 * 1045222111827 := rfl
  have hBridge37 : (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) = N3.frac (2947351541976725370601) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082P02LogY ^ 2) = (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogY) := pow_two q11EdgeS002G025082P02LogY
  have hBridge39 : (q11EdgeS002G025082P02LogY ^ 2) = N3.frac (2947351541976725370601) (1092489263052093693277929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1092489263052093693277929 - (2947351541976725370601 : Int) * 1) * (1092489263052093693277929 : Int) = (1089541911510116967907328 : Int) * 1 * 1092489263052093693277929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2)) = N3.frac (1089541911510116967907328) (1092489263052093693277929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1777099126096448087379264200748148266046997327158171292468209625527472508505441237897915038407096270481489099378688184574491515422833100042561413063791997667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1092489263052093693277929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1772304812754719525330418917983406638636028107801136316089762912120561477483876864027670460182878985069209229540110536005084242989447167910494515309674758144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1089541911510116967907328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349 : Int) * 1092489263052093693277929 * (1772304812754719525330418917983406638636028107801136316089762912120561477483876864027670460182878985069209229540110536005084242989447167910494515309674758144 : Int) = (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349 : Int) * 1777099126096448087379264200748148266046997327158171292468209625527472508505441237897915038407096270481489099378688184574491515422833100042561413063791997667 * (1089541911510116967907328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))) = N3.frac (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349) (1772304812754719525330418917983406638636028107801136316089762912120561477483876864027670460182878985069209229540110536005084242989447167910494515309674758144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1772304812754719525330418917983406638636028107801136316089762912120561477483876864027670460182878985069209229540110536005084242989447167910494515309674758144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349 : Int) * (886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 : Int) = (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349 : Int) * 1 * 1772304812754719525330418917983406638636028107801136316089762912120561477483876864027670460182878985069209229540110536005084242989447167910494515309674758144 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2)))) = N3.frac (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349) (886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G025082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G025082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G025082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((990932595879 : Int) * 549755813888 - (495466297939 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G025082P02LogUp - q11EdgeS002G025082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990932595878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (495466297939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (990932595878 : Int) = (1 : Int) * 1099511627776 * (495466297939 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082P02LogUp - q11EdgeS002G025082P02LogDown) / q11EdgeS002G025082P02LogDown) = N3.frac (1) (990932595878) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (341168676455283508626105641711805777937435410751718740847279360583208084415646296325326563585204204625822776686471278180978716775468579822770194197112390942720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-65115381623146329014133891970441314636864172540217690064702486918048933128802657498260031595741920460890621854359605136496459191544824 : Int) * 886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 - (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349 : Int) * 626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355) * (341168676455283508626105641711805777937435410751718740847279360583208084415646296325326563585204204625822776686471278180978716775468579822770194197112390942720 : Int) = (-35472968681196810793717928277401873374302185770235422132378748082112664368352770769396014186306747307559774286121636539608829208639034371324168588050495289501 : Int) * 626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 * 886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) = N3.frac (-35472968681196810793717928277401873374302185770235422132378748082112664368352770769396014186306747307559774286121636539608829208639034371324168588050495289501) (341168676455283508626105641711805777937435410751718740847279360583208084415646296325326563585204204625822776686471278180978716775468579822770194197112390942720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (341168676455283508626105641711805777937435410751718740847279360583208084415646296325326563585204204625822776686471278180978716775468579822770194197112390942720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32536380429771757948504032298260286134475270342990755161979614313431557122769002563984543188591404402334478062293174570176955869242532713200587672911872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35472968681196810793717928277401873374302185770235422132378748082112664368352770769396014186306747307559774286121636539608829208639034371324168588050495289501 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 341168676455283508626105641711805777937435410751718740847279360583208084415646296325326563585204204625822776686471278180978716775468579822770194197112390942720) * (32536380429771757948504032298260286134475270342990755161979614313431557122769002563984543188591404402334478062293174570176955869242532713200587672911872000000000000000000000 : Int) = (41722034805250082933230194625478691694247227931702323426452019563233372723795539320614125073802311562926982669691507292222741399297109715619533166080129564674508126057819123 : Int) * 341168676455283508626105641711805777937435410751718740847279360583208084415646296325326563585204204625822776686471278180978716775468579822770194197112390942720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) + ((q11EdgeS002G025082P02LogK : Rat) * L2.lo)) = N3.frac (41722034805250082933230194625478691694247227931702323426452019563233372723795539320614125073802311562926982669691507292222741399297109715619533166080129564674508126057819123) (32536380429771757948504032298260286134475270342990755161979614313431557122769002563984543188591404402334478062293174570176955869242532713200587672911872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-65115381623146329014133891970441314636864172540217690064702486918048933128802657498260031595741920460890621854359605136496459191544824 : Int) * 886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 + (35588329504618469308792467346669820652807322864159687131258467542299518415571981805734838263827402407624110502311128856598977267775748312349 : Int) * 626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355) * (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 : Int) = (-11824322893732261130234736573726835201367442944824506490246714226384524433110921066255611398626918963911437046340594223014580809689938263370557466908098260257 : Int) * 626260766751817749760206922598846707395650018974869558454025796875278599224571800897848368630069008566237559915263489384131871708853355 * 886152406377359762665209458991703319318014053900568158044881456060280738741938432013835230091439492534604614770055268002542121494723583955247257654837379072 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) = N3.frac (-11824322893732261130234736573726835201367442944824506490246714226384524433110921066255611398626918963911437046340594223014580809689938263370557466908098260257) (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990932595878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11824322893732261130234736573726835201367442944824506490246714226384524433110921066255611398626918963911437046340594223014580809689938263370557466908098260257 : Int) * 990932595878 + (1 : Int) * 113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240) * (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 : Int) = (-11824322893617497631057480408019212776844569347573024968575936873875681718780482215074460386596622124230024834542615165111523861716490175036016974390343462177 : Int) * 113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 * 990932595878 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) + ((q11EdgeS002G025082P02LogUp - q11EdgeS002G025082P02LogDown) / q11EdgeS002G025082P02LogDown)) = N3.frac (-11824322893617497631057480408019212776844569347573024968575936873875681718780482215074460386596622124230024834542615165111523861716490175036016974390343462177) (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10845460143257252649501344099420095378158423447663585053993204771143852374256334187994847729530468134111492687431058190058985289747510904400195890970624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11824322893617497631057480408019212776844569347573024968575936873875681718780482215074460386596622124230024834542615165111523861716490175036016974390343462177 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240) * (10845460143257252649501344099420095378158423447663585053993204771143852374256334187994847729530468134111492687431058190058985289747510904400195890970624000000000000000000000 : Int) = (13907344935094306549046060880098795836159086283622325696140268228446929520478954227188803905780204137852910064322427716510246150714752438043999709764696167205076558312933039 : Int) * 113722892151761169542035213903935259312478470250572913615759786861069361471882098775108854528401401541940925562157092726992905591822859940923398065704130314240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) + ((q11EdgeS002G025082P02LogUp - q11EdgeS002G025082P02LogDown) / q11EdgeS002G025082P02LogDown)) + ((q11EdgeS002G025082P02LogK : Rat) * L2.hi)) = N3.frac (13907344935094306549046060880098795836159086283622325696140268228446929520478954227188803905780204137852910064322427716510246150714752438043999709764696167205076558312933039) (10845460143257252649501344099420095378158423447663585053993204771143852374256334187994847729530468134111492687431058190058985289747510904400195890970624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32536380429771757948504032298260286134475270342990755161979614313431557122769002563984543188591404402334478062293174570176955869242532713200587672911872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1409925191336 : Int) * 32536380429771757948504032298260286134475270342990755161979614313431557122769002563984543188591404402334478062293174570176955869242532713200587672911872000000000000000000000 ≤ (41722034805250082933230194625478691694247227931702323426452019563233372723795539320614125073802311562926982669691507292222741399297109715619533166080129564674508126057819123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20614100321301441281205239864467513860148567066240462936849754246452705260468174153144335898961663136252639851206437786462952624319576060068093038309705293972105822310760448 rfl
  have hInt115 : (41722034805250082933230194625478691694247227931702323426452019563233372723795539320614125073802311562926982669691507292222741399297109715619533166080129564674508126057819123 : Int) * 1099511627776 < ((1409925191336 : Int)+1) * 32536380429771757948504032298260286134475270342990755161979614313431557122769002563984543188591404402334478062293174570176955869242532713200587672911872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11922280108470316667298792433792772274326703276750292225129860066978851862300828410840207289629741266081838211086736783714003244922956653132494634602166706027894177689239551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) + ((q11EdgeS002G025082P02LogK : Rat) * L2.lo))) = N3.frac (1409925191336) 1099511627776 := root129_rdn_cert (1409925191336 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10845460143257252649501344099420095378158423447663585053993204771143852374256334187994847729530468134111492687431058190058985289747510904400195890970624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1409925191338 : Int)-1) * 10845460143257252649501344099420095378158423447663585053993204771143852374256334187994847729530468134111492687431058190058985289747510904400195890970624000000000000000000000 < (13907344935094306549046060880098795836159086283622325696140268228446929520478954227188803905780204137852910064322427716510246150714752438043999709764696167205076558312933039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8060689550438801264668246719963409253070372919275967428121950366318376393707685498433477729896138664774307468983669391487982704682603596014410895437707041352790103780491263 rfl
  have hInt119 : (13907344935094306549046060880098795836159086283622325696140268228446929520478954227188803905780204137852910064322427716510246150714752438043999709764696167205076558312933039 : Int) * 1099511627776 ≤ (1409925191338 : Int) * 10845460143257252649501344099420095378158423447663585053993204771143852374256334187994847729530468134111492687431058190058985289747510904400195890970624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2784770592818451384833097379456686125088050528387617625871254404825475980548648689561369999634329469337185218447388798571002585064907308385784995532916958647209896219508736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) + ((q11EdgeS002G025082P02LogUp - q11EdgeS002G025082P02LogDown) / q11EdgeS002G025082P02LogDown)) + ((q11EdgeS002G025082P02LogK : Rat) * L2.hi))) = N3.frac (1409925191338) 1099511627776 := root129_rup_cert (1409925191338 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082P02LogPositive.lo = N3.frac (176240648917) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G025082P02LogPositive.hi = N3.frac (704962595669) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1409925191336 : Int) * 137438953472 = (176240648917 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) + ((q11EdgeS002G025082P02LogK : Rat) * L2.lo))) = q11EdgeS002G025082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1409925191338 : Int) * 549755813888 = (704962595669 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082P02LogY * q11EdgeS002G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P02LogY) * q11EdgeS002G025082P02LogP6) / ((1 : Rat) - (q11EdgeS002G025082P02LogY ^ 2))))) + ((q11EdgeS002G025082P02LogUp - q11EdgeS002G025082P02LogDown) / q11EdgeS002G025082P02LogDown)) + ((q11EdgeS002G025082P02LogK : Rat) * L2.hi))) = q11EdgeS002G025082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082P02LogValue : QI := ⟨((176240648917 : Rat) / 137438953472), ((704962595669 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P02LogValue_exact : logI q11EdgeS002G025082P02LogArgument = q11EdgeS002G025082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P02LogArgument q11EdgeS002G025082P02LogK q11EdgeS002G025082P02LogPositive q11EdgeS002G025082P02LogValue q11EdgeS002G025082P02LogK_exact q11EdgeS002G025082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P02LogArgument = N3.frac (91314072572243731030513368363293530539579001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (91314072572243731030513368363293530539579001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91314072572243731030513368363293530539579000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P02LogPositive.lo = N3.frac (176240648917) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G025082P02LogPositive.hi = N3.frac (704962595669) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082P02LogValue.lo = N3.frac (176240648917) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G025082P02LogValue.hi = N3.frac (704962595669) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176240648917 : Int) * 137438953472 = (176240648917 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G025082P02LogPositive.lo = q11EdgeS002G025082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (704962595669 : Int) * 549755813888 = (704962595669 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082P02LogPositive.hi = q11EdgeS002G025082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P02AtanMagnitude : Rat := ((9510620360353989664501 : Rat) / 928532677650000000000)
def q11EdgeS002G025082P02AtanReduced : Rat := ((928532677650000000000 : Rat) / 9510620360353989664501)
def q11EdgeS002G025082P02AtanRatio : Rat := ((928532677650000000000 : Rat) / 9510620360353989664501)
def q11EdgeS002G025082P02AtanDown : Rat := ((107346570167 : Rat) / 1099511627776)
def q11EdgeS002G025082P02AtanUp : Rat := ((13418321271 : Rat) / 137438953472)
def q11EdgeS002G025082P02AtanIndex : Nat := 0
theorem q11EdgeS002G025082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P02AtanArgument = q11EdgeS002G025082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P02AtanArgument = N3.frac (9510620360353989664501) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (9510620360353989664501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9510620360353989664501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P02AtanMagnitude = N3.frac (9510620360353989664501) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9510620360353989664501 : Int) * 928532677650000000000 = (9510620360353989664501 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082P02AtanArgument = q11EdgeS002G025082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P02AtanMagnitude = q11EdgeS002G025082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P02AtanMagnitude = N3.frac (9510620360353989664501) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (9510620360353989664501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8582087682703989664500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (9510620360353989664501 : Int) = (928532677650000000000 : Int) * 1 * (9510620360353989664501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P02AtanMagnitude) = N3.frac (928532677650000000000) (9510620360353989664501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P02AtanReduced = N3.frac (928532677650000000000) (9510620360353989664501) := rfl
  have hInt14 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 9510620360353989664501 = (928532677650000000000 : Int) * 9510620360353989664501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P02AtanMagnitude) = q11EdgeS002G025082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P02AtanIndex_exact : atIdx q11EdgeS002G025082P02AtanReduced = q11EdgeS002G025082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P02AtanReduced = N3.frac (928532677650000000000) (9510620360353989664501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9510620360353989664501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9510620360353989664500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (928532677650000000000 : Int) * 8 < (1 : Int) * 9510620360353989664501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2082358939153989664500 rfl
  have hBridge13 : q11EdgeS002G025082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082P02AtanIndex]
theorem q11EdgeS002G025082P02AtanRatio_exact : (q11EdgeS002G025082P02AtanReduced - (q11EdgeS002G025082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P02AtanReduced * ((q11EdgeS002G025082P02AtanIndex : Rat) / 4)) = q11EdgeS002G025082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P02AtanReduced = N3.frac (928532677650000000000) (9510620360353989664501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 1 - (0 : Int) * 9510620360353989664501) * (9510620360353989664501 : Int) = (928532677650000000000 : Int) * 9510620360353989664501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082P02AtanReduced - ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (928532677650000000000) (9510620360353989664501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9510620360353989664501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082P02AtanReduced * ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P02AtanReduced * ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (928532677650000000000 : Int) * 1 * (9510620360353989664501 : Int) = (928532677650000000000 : Int) * 9510620360353989664501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P02AtanReduced - ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P02AtanReduced * ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (928532677650000000000) (9510620360353989664501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P02AtanRatio = N3.frac (928532677650000000000) (9510620360353989664501) := rfl
  have hInt35 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9510620360353989664501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (928532677650000000000 : Int) * 9510620360353989664501 = (928532677650000000000 : Int) * 9510620360353989664501 := rfl
  have hBridge38 : ((q11EdgeS002G025082P02AtanReduced - ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P02AtanReduced * ((q11EdgeS002G025082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P02AtanDown_exact : rdn q11EdgeS002G025082P02AtanRatio = q11EdgeS002G025082P02AtanDown := by
  have hBridge1 : q11EdgeS002G025082P02AtanRatio = N3.frac (928532677650000000000) (9510620360353989664501) := rfl
  have hInt2 : 0 < (9510620360353989664501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107346570167 : Int) * 9510620360353989664501 ≤ (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1721017927650614458333 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 < ((107346570167 : Int)+1) * 9510620360353989664501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7789602432703375206167 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P02AtanRatio) = N3.frac (107346570167) 1099511627776 := root129_rdn_cert (107346570167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107346570167 : Int) * 1099511627776 = (107346570167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P02AtanRatio) = q11EdgeS002G025082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P02AtanUp_exact : rup q11EdgeS002G025082P02AtanRatio = q11EdgeS002G025082P02AtanUp := by
  have hBridge1 : q11EdgeS002G025082P02AtanRatio = N3.frac (928532677650000000000) (9510620360353989664501) := rfl
  have hInt2 : 0 < (9510620360353989664501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107346570168 : Int)-1) * 9510620360353989664501 < (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1721017927650614458332 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 ≤ (107346570168 : Int) * 9510620360353989664501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7789602432703375206168 rfl
  have hBridge5 : (rup q11EdgeS002G025082P02AtanRatio) = N3.frac (107346570168) 1099511627776 := root129_rup_cert (107346570168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P02AtanUp = N3.frac (13418321271) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107346570168 : Int) * 137438953472 = (13418321271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P02AtanRatio) = q11EdgeS002G025082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P02AtanH0 : Rat := ((8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G025082P02AtanH1 : Rat := ((2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G025082P02AtanH2 : Rat := ((1216149893137166698158872685244188198643687275360649164710315251843408525813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G025082P02AtanH3 : Rat := ((143624356165871933626258739898958398526995984713119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G025082P02AtanH4 : Rat := ((13194474440621353032096935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P02AtanP1 : Rat := ((11523286126618654407889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082P02AtanP2 : Rat := ((132786123155921951386814850572428489185436321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082P02AtanP3 : Rat := ((1530132490770111477551432753791135751340237158721593393090369536369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082P02AtanP4 : Rat := ((17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082P02AtanP5 : Rat := ((203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082P02AtanP6 : Rat := ((2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082P02AtanH6_exact : hsum (-q11EdgeS002G025082P02AtanDown ^ 2) 6 0 = q11EdgeS002G025082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge8 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (-11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P02AtanH5_exact : hsum (-q11EdgeS002G025082P02AtanDown ^ 2) 5 1 = q11EdgeS002G025082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge8 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (-11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11523286126618654407889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH6)) = q11EdgeS002G025082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P02AtanDown ^ 2) 5 0 q11EdgeS002G025082P02AtanH6 q11EdgeS002G025082P02AtanH5 q11EdgeS002G025082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef265681349b3a38 : q11EdgeS002G025082P02AtanH4 = N3.frac (13194474440621353032096935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanH4_exact : hsum (-q11EdgeS002G025082P02AtanDown ^ 2) 4 2 = q11EdgeS002G025082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge8 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (-11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P02AtanH4 = N3.frac (13194474440621353032096935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef265681349b3a38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11523286126618654407889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11523286126618654407889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH5) = N3.frac (-11523286126618654407889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11523286126618654407889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194474440621353032096935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH5)) = N3.frac (13194474440621353032096935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194474440621353032096935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194474440621353032096935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH5)) = q11EdgeS002G025082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P02AtanDown ^ 2) 4 1 q11EdgeS002G025082P02AtanH5 q11EdgeS002G025082P02AtanH4 q11EdgeS002G025082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fd28d37f367d1853 : q11EdgeS002G025082P02AtanH3 = N3.frac (143624356165871933626258739898958398526995984713119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanH3_exact : hsum (-q11EdgeS002G025082P02AtanDown ^ 2) 3 3 = q11EdgeS002G025082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge8 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (-11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P02AtanH3 = N3.frac (143624356165871933626258739898958398526995984713119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd28d37f367d1853
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P02AtanH4 = N3.frac (13194474440621353032096935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef265681349b3a38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11523286126618654407889 : Int) * (13194474440621353032096935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-152043704269636467986579791421945774134476720215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH4) = N3.frac (-152043704269636467986579791421945774134476720215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-152043704269636467986579791421945774134476720215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143624356165871933626258739898958398526995984713119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH4)) = N3.frac (143624356165871933626258739898958398526995984713119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143624356165871933626258739898958398526995984713119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143624356165871933626258739898958398526995984713119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH4)) = q11EdgeS002G025082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P02AtanDown ^ 2) 3 2 q11EdgeS002G025082P02AtanH4 q11EdgeS002G025082P02AtanH3 q11EdgeS002G025082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba5e2fb09404d769 : q11EdgeS002G025082P02AtanH2 = N3.frac (1216149893137166698158872685244188198643687275360649164710315251843408525813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanH2_exact : hsum (-q11EdgeS002G025082P02AtanDown ^ 2) 2 4 = q11EdgeS002G025082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge8 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (-11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P02AtanH2 = N3.frac (1216149893137166698158872685244188198643687275360649164710315251843408525813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba5e2fb09404d769
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P02AtanH3 = N3.frac (143624356165871933626258739898958398526995984713119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd28d37f367d1853
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11523286126618654407889 : Int) * (143624356165871933626258739898958398526995984713119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1655024550850728448470496554130866564951813034830954653591569130475395791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH3) = N3.frac (-1655024550850728448470496554130866564951813034830954653591569130475395791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1655024550850728448470496554130866564951813034830954653591569130475395791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216149893137166698158872685244188198643687275360649164710315251843408525813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH3)) = N3.frac (1216149893137166698158872685244188198643687275360649164710315251843408525813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216149893137166698158872685244188198643687275360649164710315251843408525813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216149893137166698158872685244188198643687275360649164710315251843408525813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH3)) = q11EdgeS002G025082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P02AtanDown ^ 2) 2 3 q11EdgeS002G025082P02AtanH3 q11EdgeS002G025082P02AtanH2 q11EdgeS002G025082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc19835f537cbdf5 : q11EdgeS002G025082P02AtanH1 = N3.frac (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanH1_exact : hsum (-q11EdgeS002G025082P02AtanDown ^ 2) 1 5 = q11EdgeS002G025082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge8 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (-11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P02AtanH1 = N3.frac (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc19835f537cbdf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P02AtanH2 = N3.frac (1216149893137166698158872685244188198643687275360649164710315251843408525813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba5e2fb09404d769
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11523286126618654407889 : Int) * (1216149893137166698158872685244188198643687275360649164710315251843408525813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14014043191476272119886411845983285359105212315056502030285790658577867906390765587722375887338757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH2) = N3.frac (-14014043191476272119886411845983285359105212315056502030285790658577867906390765587722375887338757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14014043191476272119886411845983285359105212315056502030285790658577867906390765587722375887338757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH2)) = N3.frac (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH2)) = q11EdgeS002G025082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P02AtanDown ^ 2) 1 4 q11EdgeS002G025082P02AtanH2 q11EdgeS002G025082P02AtanH1 q11EdgeS002G025082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fa643b038977b3b6 : q11EdgeS002G025082P02AtanH0 = N3.frac (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanH0_exact : hsum (-q11EdgeS002G025082P02AtanDown ^ 2) 0 6 = q11EdgeS002G025082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge8 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (-11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P02AtanH0 = N3.frac (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa643b038977b3b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P02AtanH1 = N3.frac (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc19835f537cbdf5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11523286126618654407889 : Int) * (2453050983297174873046363658779849407007018511006877447258547266376085915370249069688798834524406523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-28267208363716583753164216653979423615100318963607243983170936645887301512144218248672116749894840435338129906405694259947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH1) = N3.frac (-28267208363716583753164216653979423615100318963607243983170936645887301512144218248672116749894840435338129906405694259947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-28267208363716583753164216653979423615100318963607243983170936645887301512144218248672116749894840435338129906405694259947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH1)) = N3.frac (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P02AtanDown ^ 2)) * q11EdgeS002G025082P02AtanH1)) = q11EdgeS002G025082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P02AtanDown ^ 2) 0 5 q11EdgeS002G025082P02AtanH1 q11EdgeS002G025082P02AtanH0 q11EdgeS002G025082P02AtanH1_exact hBridge33
theorem q11EdgeS002G025082P02AtanP0_exact : (q11EdgeS002G025082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c920065ff84586c8 : q11EdgeS002G025082P02AtanP1 = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanP1_exact : (q11EdgeS002G025082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P02AtanP1 = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c920065ff84586c8
  have hBridge2 : q11EdgeS002G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge10 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11523286126618654407889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02AtanP0 * (q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11523286126618654407889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11523286126618654407889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P02AtanP0 * (q11EdgeS002G025082P02AtanDown ^ 2)) = q11EdgeS002G025082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02AtanDown ^ 2) 0 q11EdgeS002G025082P02AtanP0 q11EdgeS002G025082P02AtanP1 q11EdgeS002G025082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c31d7c96f356825e : q11EdgeS002G025082P02AtanP2 = N3.frac (132786123155921951386814850572428489185436321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanP2_exact : (q11EdgeS002G025082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P02AtanP2 = N3.frac (132786123155921951386814850572428489185436321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c31d7c96f356825e
  have hBridge2 : q11EdgeS002G025082P02AtanP1 = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c920065ff84586c8
  have hBridge3 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge10 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11523286126618654407889 : Int) * (11523286126618654407889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (132786123155921951386814850572428489185436321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02AtanP1 * (q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (132786123155921951386814850572428489185436321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132786123155921951386814850572428489185436321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (132786123155921951386814850572428489185436321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P02AtanP1 * (q11EdgeS002G025082P02AtanDown ^ 2)) = q11EdgeS002G025082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02AtanDown ^ 2) 1 q11EdgeS002G025082P02AtanP1 q11EdgeS002G025082P02AtanP2 q11EdgeS002G025082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_610b5112be432a49 : q11EdgeS002G025082P02AtanP3 = N3.frac (1530132490770111477551432753791135751340237158721593393090369536369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanP3_exact : (q11EdgeS002G025082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P02AtanP3 = N3.frac (1530132490770111477551432753791135751340237158721593393090369536369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_610b5112be432a49
  have hBridge2 : q11EdgeS002G025082P02AtanP2 = N3.frac (132786123155921951386814850572428489185436321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c31d7c96f356825e
  have hBridge3 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge10 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132786123155921951386814850572428489185436321 : Int) * (11523286126618654407889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1530132490770111477551432753791135751340237158721593393090369536369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02AtanP2 * (q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (1530132490770111477551432753791135751340237158721593393090369536369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1530132490770111477551432753791135751340237158721593393090369536369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1530132490770111477551432753791135751340237158721593393090369536369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P02AtanP2 * (q11EdgeS002G025082P02AtanDown ^ 2)) = q11EdgeS002G025082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02AtanDown ^ 2) 2 q11EdgeS002G025082P02AtanP2 q11EdgeS002G025082P02AtanP3 q11EdgeS002G025082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_69822b66d5b057db : q11EdgeS002G025082P02AtanP4 = N3.frac (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanP4_exact : (q11EdgeS002G025082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P02AtanP4 = N3.frac (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69822b66d5b057db
  have hBridge2 : q11EdgeS002G025082P02AtanP3 = N3.frac (1530132490770111477551432753791135751340237158721593393090369536369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_610b5112be432a49
  have hBridge3 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge10 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1530132490770111477551432753791135751340237158721593393090369536369 : Int) * (11523286126618654407889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02AtanP3 * (q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P02AtanP3 * (q11EdgeS002G025082P02AtanDown ^ 2)) = q11EdgeS002G025082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02AtanDown ^ 2) 3 q11EdgeS002G025082P02AtanP3 q11EdgeS002G025082P02AtanP4 q11EdgeS002G025082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6468a11a6633c0a2 : q11EdgeS002G025082P02AtanP5 = N3.frac (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanP5_exact : (q11EdgeS002G025082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P02AtanP5 = N3.frac (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6468a11a6633c0a2
  have hBridge2 : q11EdgeS002G025082P02AtanP4 = N3.frac (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69822b66d5b057db
  have hBridge3 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge10 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17632154502779671854810889576946473051041796564868410600821262615454887105884567146015041 : Int) * (11523286126618654407889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02AtanP4 * (q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P02AtanP4 * (q11EdgeS002G025082P02AtanDown ^ 2)) = q11EdgeS002G025082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02AtanDown ^ 2) 4 q11EdgeS002G025082P02AtanP4 q11EdgeS002G025082P02AtanP5 q11EdgeS002G025082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92ff92f70e946fe1 : q11EdgeS002G025082P02AtanP6 = N3.frac (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanP6_exact : (q11EdgeS002G025082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P02AtanP6 = N3.frac (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92ff92f70e946fe1
  have hBridge2 : q11EdgeS002G025082P02AtanP5 = N3.frac (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6468a11a6633c0a2
  have hBridge3 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107346570167 : Int) * (107346570167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11523286126618654407889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P02AtanDown ^ 2) = (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanDown) := pow_two q11EdgeS002G025082P02AtanDown
  have hBridge10 : (q11EdgeS002G025082P02AtanDown ^ 2) = N3.frac (11523286126618654407889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203180361364277631223099533311709051620998006192101772820544440441925382726621540234072895877922163795743058449 : Int) * (11523286126618654407889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P02AtanP5 * (q11EdgeS002G025082P02AtanDown ^ 2)) = N3.frac (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P02AtanP5 * (q11EdgeS002G025082P02AtanDown ^ 2)) = q11EdgeS002G025082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P02AtanDown ^ 2) 5 q11EdgeS002G025082P02AtanP5 q11EdgeS002G025082P02AtanP6 q11EdgeS002G025082P02AtanP5_exact hBridge19
def q11EdgeS002G025082P02AtanSeries : QI := ⟨((15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Rat) / (45045 * 2 ^ 520)), ((15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G025082P02AtanShifted : QI := ⟨((15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Rat) / (45045 * 2 ^ 520)), ((15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G025082P02AtanPositive : QI := ⟨((4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G025082P02AtanValue : QI := ⟨((1620101388649 : Rat) / 1099511627776), ((1620101388651 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_afb9c30b1d7c9f81 : q11EdgeS002G025082P02AtanSeries.lo = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc4599c76162431b : q11EdgeS002G025082P02AtanSeries.hi = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanSeries_exact : atser q11EdgeS002G025082P02AtanRatio = q11EdgeS002G025082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P02AtanRatio q11EdgeS002G025082P02AtanDown q11EdgeS002G025082P02AtanUp q11EdgeS002G025082P02AtanH0 q11EdgeS002G025082P02AtanP6 q11EdgeS002G025082P02AtanSeries
    q11EdgeS002G025082P02AtanDown_exact q11EdgeS002G025082P02AtanUp_exact q11EdgeS002G025082P02AtanH0_exact q11EdgeS002G025082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P02AtanDown = N3.frac (107346570167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082P02AtanUp = N3.frac (13418321271) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G025082P02AtanH0 = N3.frac (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa643b038977b3b6
  have hBridge7 : q11EdgeS002G025082P02AtanP6 = N3.frac (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92ff92f70e946fe1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (107346570167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107346570167 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (107346570167 : Int) * (8919228619207421679404595714336456720937330253189652227975063733767456708776210521143049032365782745490066360979164370287893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (957448600807264015235362412631285939240257860033674878448653059423165298849780367408245949997174951498627311420336218900135675915088131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanH0) = N3.frac (957448600807264015235362412631285939240257860033674878448653059423165298849780367408245949997174951498627311420336218900135675915088131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (107346570167 : Int) * (2341305439310345286039777493108425888533131729628338706683007916163593185757128218573900750873606617637604968356853873137548013704161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (251331108623306740336866660217030998582341145918802533808589541099071609365720629335558949628547599328590701513546828988125514295425196366364887 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanP6) = N3.frac (251331108623306740336866660217030998582341145918802533808589541099071609365720629335558949628547599328590701513546828988125514295425196366364887) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (251331108623306740336866660217030998582341145918802533808589541099071609365720629335558949628547599328590701513546828988125514295425196366364887 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (251331108623306740336866660217030998582341145918802533808589541099071609365720629335558949628547599328590701513546828988125514295425196366364887 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanP6) / (13 : Rat)) = N3.frac (251331108623306740336866660217030998582341145918802533808589541099071609365720629335558949628547599328590701513546828988125514295425196366364887) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((957448600807264015235362412631285939240257860033674878448653059423165298849780367408245949997174951498627311420336218900135675915088131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (251331108623306740336866660217030998582341145918802533808589541099071609365720629335558949628547599328590701513546828988125514295425196366364887 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanH0) - ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanP6) / (13 : Rat))) = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((957448600807264015235362412631285939240257860033674878448653059423165298849780367408245949997174951498627311420336218900135675915088131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (251331108623306740336866660217030998582341145918802533808589541099071609365720629335558949628547599328590701513546828988125514295425196366364887 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15047296348108291065661457823832641081885223134611001943527668176613345346815921986288521433846788785824813467139300790061488400408140339867018206499121364295183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanH0) + ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanP6) / (13 : Rat))) = N3.frac (15047296348108291065661457823832641081885223134611001943527668176613345346815921986288521433846788785824813467139300790061488400408140339867018206499121364295183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13418321271 : Int) * 1099511627776 - (107346570167 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082P02AtanUp - q11EdgeS002G025082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15047296348108291065661457823832641081885223134611001943527668176613345346815921986288521433846788785824813467139300790061488400408140339867018206499121364295183 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanH0) + ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P02AtanUp - q11EdgeS002G025082P02AtanDown)) = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082P02AtanSeries.lo = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afb9c30b1d7c9f81
  have hBridge52 : q11EdgeS002G025082P02AtanSeries.hi = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc4599c76162431b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanH0) - ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanP6) / (13 : Rat))) = q11EdgeS002G025082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanH0) + ((q11EdgeS002G025082P02AtanDown * q11EdgeS002G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P02AtanUp - q11EdgeS002G025082P02AtanDown)) = q11EdgeS002G025082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_814886d24fdd80b8 : q11EdgeS002G025082P02AtanShifted.lo = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d0ab076a80fb879 : q11EdgeS002G025082P02AtanShifted.hi = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanShifted_exact : atanS q11EdgeS002G025082P02AtanReduced = q11EdgeS002G025082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P02AtanReduced q11EdgeS002G025082P02AtanRatio q11EdgeS002G025082P02AtanIndex q11EdgeS002G025082P02AtanSeries q11EdgeS002G025082P02AtanShifted
    q11EdgeS002G025082P02AtanIndex_exact q11EdgeS002G025082P02AtanRatio_exact q11EdgeS002G025082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P02AtanSeries.lo = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afb9c30b1d7c9f81
  have hBridge5 : q11EdgeS002G025082P02AtanSeries.hi = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc4599c76162431b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082P02AtanSeries.lo) = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082P02AtanSeries.hi) = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082P02AtanShifted.lo = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814886d24fdd80b8
  have hBridge17 : q11EdgeS002G025082P02AtanShifted.hi = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0ab076a80fb879
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082P02AtanSeries.lo) = q11EdgeS002G025082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082P02AtanSeries.hi) = q11EdgeS002G025082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6ca566dbf444d8be : q11EdgeS002G025082P02AtanPositive.lo = N3.frac (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_545edb60844792aa : q11EdgeS002G025082P02AtanPositive.hi = N3.frac (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P02AtanPositive_exact : atanP q11EdgeS002G025082P02AtanMagnitude = q11EdgeS002G025082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P02AtanMagnitude q11EdgeS002G025082P02AtanReduced q11EdgeS002G025082P02AtanShifted q11EdgeS002G025082P02AtanPositive
    q11EdgeS002G025082P02AtanReduced_exact q11EdgeS002G025082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P02AtanMagnitude = N3.frac (9510620360353989664501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (9510620360353989664501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8582087682703989664500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P02AtanShifted.lo = N3.frac (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814886d24fdd80b8
  have hBridge24 : q11EdgeS002G025082P02AtanShifted.hi = N3.frac (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0ab076a80fb879
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15047296348248910229110441693895225129101256310853447546864011802103796072062246856263657776205107974237308462980195194173852161736465793931491747310743205273103 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P02AtanShifted.hi) = N3.frac (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15047296348106549341078698308122106595929919109790826319386450875054051821296105420035616989885493362303887632275953656499999520883252630052950909888302455628273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P02AtanShifted.lo) = N3.frac (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P02AtanPositive.lo = N3.frac (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ca566dbf444d8be
  have hBridge46 : q11EdgeS002G025082P02AtanPositive.hi = N3.frac (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_545edb60844792aa
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P02AtanShifted.hi) = q11EdgeS002G025082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P02AtanShifted.lo) = q11EdgeS002G025082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P02AtanValue_exact : atanI q11EdgeS002G025082P02AtanArgument = q11EdgeS002G025082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P02AtanArgument q11EdgeS002G025082P02AtanMagnitude q11EdgeS002G025082P02AtanPositive q11EdgeS002G025082P02AtanValue
    q11EdgeS002G025082P02AtanMagnitude_exact q11EdgeS002G025082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P02AtanArgument = N3.frac (9510620360353989664501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (9510620360353989664501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9510620360353989664501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P02AtanPositive.lo = N3.frac (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ca566dbf444d8be
  have hBridge10 : q11EdgeS002G025082P02AtanPositive.hi = N3.frac (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_545edb60844792aa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620101388649 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 284329832419329697869443985379641285284055942797028431427672171584442582149867845087925074995432493021070071678212272722384818598976989496744792268324091840112748749737951232 rfl
  have hInt13 : (4345270194518528557955225254543889148609754812472560704741923916008508033344297987834807550925225502404930647506619508153327044230700962501611722960505261066987713469134280557 : Int) * 1099511627776 < ((1620101388649 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2664667766234304512825438612492342790947916876483168637417825021933364355031103461406412951180974562156163742052306595249819007823211161104998878236944746559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P02AtanPositive.lo) = N3.frac (1620101388649) 1099511627776 := root129_rdn_cert (1620101388649 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620101388651 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 320856460553448286799094653377075314178069674609890430937214306935668879117996355418884964754694073818432842931102533015113820384878889274045010113911580345878453218101428223 rfl
  have hInt17 : (4345270194521243876421503433946709293638817779864512735327352444027214016147291294042952173118752402774633417324700974613483168759963243957686365853267613823414972776250468499 : Int) * 1099511627776 ≤ (1620101388651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2628141138100185923895787944494908762053903144670306637908282886582138058062974951075453061421712981358800970799416334957090006037309261327698660391357258054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G025082P02AtanPositive.hi) = N3.frac (1620101388651) 1099511627776 := root129_rup_cert (1620101388651 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P02AtanValue.lo = N3.frac (1620101388649) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082P02AtanValue.hi = N3.frac (1620101388651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620101388649 : Int) * 1099511627776 = (1620101388649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P02AtanPositive.lo) = q11EdgeS002G025082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620101388651 : Int) * 1099511627776 = (1620101388651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P02AtanPositive.hi) = q11EdgeS002G025082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P02 : EV := ⟨⟨((-446680279829 : Rat) / 1099511627776), ((-223340139913 : Rat) / 549755813888)⟩, ⟨((176240648917 : Rat) / 274877906944), ((704962595669 : Rat) / 1099511627776)⟩, ⟨((1620101388649 : Rat) / 1099511627776), ((1620101388651 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082P02AtU_exact : edge q11EdgeS002G025082P02U q11EdgeS002G025082Y = q11EdgeS002G025082P02 := by
  refine q11Edge082_exact q11EdgeS002G025082P02U q11EdgeS002G025082Y q11EdgeS002G025082P02LogArgument q11EdgeS002G025082P02AtanArgument q11EdgeS002G025082P02LogValue q11EdgeS002G025082P02AtanValue q11EdgeS002G025082P02
    q11EdgeS002G025082P02LogArgument_exact q11EdgeS002G025082P02AtanArgument_exact q11EdgeS002G025082P02LogValue_exact q11EdgeS002G025082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P02U = N3.frac (9510620360353989664501) (5032881635875131245000) := rfl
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
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (9510620360353989664501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9510620360353989664501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P02LogValue.lo = N3.frac (176240648917) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G025082P02LogValue.hi = N3.frac (704962595669) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176240648917 : Int) * (274877906944 : Int) = (176240648917 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.lo) = N3.frac (176240648917) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (704962595669 : Int) * (1099511627776 : Int) = (704962595669 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.hi) = N3.frac (704962595669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P02AtanValue.lo = N3.frac (1620101388649) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082P02AtanValue.hi = N3.frac (1620101388651) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176240648917 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-98637258027 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.lo) - (1 : Rat)) = N3.frac (-98637258027) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9510620360353989664501 : Int) * (-98637258027 : Int) * (1383427969966250818366896865280000 : Int) = (-938101514481076199596276299199527 : Int) * 5032881635875131245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.lo) - (1 : Rat))) = N3.frac (-938101514481076199596276299199527) (1383427969966250818366896865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1620101388649 : Int) * (37757313590781954649751552 : Int) = (10264172219341834647890625 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.lo) = N3.frac (10264172219341834647890625) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-938101514481076199596276299199527 : Int) * 37757313590781954649751552 + (10264172219341834647890625 : Int) * 1383427969966250818366896865280000) * (1383427969966250818366896865280000 : Int) = (-562022244364391378097563799199527 : Int) * 1383427969966250818366896865280000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.lo)) = N3.frac (-562022244364391378097563799199527) (1383427969966250818366896865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((704962595669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-394549032107 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.hi) - (1 : Rat)) = N3.frac (-394549032107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9510620360353989664501 : Int) * (-394549032107 : Int) * (5533711879865003273467587461120000 : Int) = (-3752406057914794178024751207133607 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3752406057914794178024751207133607) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1620101388651 : Int) * (37757313590781954649751552 : Int) = (10264172219354505672421875 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.hi) = N3.frac (10264172219354505672421875) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3752406057914794178024751207133607 : Int) * 37757313590781954649751552 + (10264172219354505672421875 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (-2248088977446197826674601207133607 : Int) * 5533711879865003273467587461120000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.hi)) = N3.frac (-2248088977446197826674601207133607) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1383427969966250818366896865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-446680279829 : Int) * 1383427969966250818366896865280000 ≤ (-562022244364391378097563799199527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377516610533497575770576857858048 rfl
  have hInt80 : (-562022244364391378097563799199527 : Int) * 1099511627776 < ((-446680279829 : Int)+1) * 1383427969966250818366896865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005911359432753242596320007421951 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.lo))) = N3.frac (-446680279829) 1099511627776 := root129_rdn_cert (-446680279829 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-446680279826 : Int)-1) * 5533711879865003273467587461120000 < (-2248088977446197826674601207133607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2941545307668685416551307141971967 rfl
  have hInt84 : (-2248088977446197826674601207133607 : Int) * 1099511627776 ≤ (-446680279826 : Int) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2592166572196317856916280319148032 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.hi))) = N3.frac (-446680279826) 1099511627776 := root129_rup_cert (-446680279826 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P02.g.lo = N3.frac (-446680279829) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-446680279829 : Int) * 1099511627776 = (-446680279829 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.lo))) = q11EdgeS002G025082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P02.g.hi = N3.frac (-223340139913) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-446680279826 : Int) * 549755813888 = (-223340139913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P02AtanValue.hi))) = q11EdgeS002G025082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P02.l.lo = N3.frac (176240648917) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176240648917 : Int) * 274877906944 = (176240648917 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.lo) = q11EdgeS002G025082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P02.l.hi = N3.frac (704962595669) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (704962595669 : Int) * 1099511627776 = (704962595669 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P02LogValue.hi) = q11EdgeS002G025082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P02.a.lo = N3.frac (1620101388649) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1620101388649 : Int) * 1099511627776 = (1620101388649 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082P02AtanValue.lo = q11EdgeS002G025082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P02.a.hi = N3.frac (1620101388651) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1620101388651 : Int) * 1099511627776 = (1620101388651 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082P02AtanValue.hi = q11EdgeS002G025082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P02_exact : edge (q11EdgeS002G025082X - pinnedEdge 2) q11EdgeS002G025082Y = q11EdgeS002G025082P02 := by
  rw [q11EdgeS002G025082P02U_exact]
  exact q11EdgeS002G025082P02AtU_exact

end Li2Lean.P0.Q11Data
end
