/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082F01U : Rat := ((19573885050506290474589 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082F01LogArgument : Rat := ((383950612780924228940788894033559554854718921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082F01AtanArgument : Rat := ((19573885050506290474589 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082F01U_exact : q11EdgeS002G022082X + frequencyEdge 1 = q11EdgeS002G022082F01U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 2 + (3 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (19573885050506290474589 : Int) * 5031030560458060805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G022082X + frequencyEdge 1) = N3.frac (19573885050506290474589) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082F01U = N3.frac (19573885050506290474589) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19573885050506290474589 : Int) * 5031030560458060805000 = (19573885050506290474589 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X + frequencyEdge 1) = q11EdgeS002G022082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082F01LogArgument_exact : q11EdgeS002G022082F01U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082F01LogArgument := by
  have hBridge1 : q11EdgeS002G022082F01U = N3.frac (19573885050506290474589) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19573885050506290474589 : Int) * (19573885050506290474589 : Int) * (25311268500262949416796221301077248025000000 : Int) = (383136975970433645603286394033559554854718921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082F01U * q11EdgeS002G022082F01U) = N3.frac (383136975970433645603286394033559554854718921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01U ^ 2) = (q11EdgeS002G022082F01U * q11EdgeS002G022082F01U) := pow_two q11EdgeS002G022082F01U
  have hBridge8 : (q11EdgeS002G022082F01U ^ 2) = N3.frac (383136975970433645603286394033559554854718921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383136975970433645603286394033559554854718921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (383950612780924228940788894033559554854718921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082F01U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (383950612780924228940788894033559554854718921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082F01LogArgument = N3.frac (383950612780924228940788894033559554854718921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383950612780924228940788894033559554854718921 : Int) * 25311268500262949416796221301077248025000000 = (383950612780924228940788894033559554854718921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082F01U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082F01AtanArgument_exact : q11EdgeS002G022082F01U / q11EdgeS002G022082Y = q11EdgeS002G022082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G022082F01U = N3.frac (19573885050506290474589) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19573885050506290474589 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (19573885050506290474589 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082F01U / q11EdgeS002G022082Y) = N3.frac (19573885050506290474589) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082F01AtanArgument = N3.frac (19573885050506290474589) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19573885050506290474589 : Int) * 902018187450000000000 = (19573885050506290474589 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082F01U / q11EdgeS002G022082Y) = q11EdgeS002G022082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082F01LogK : Int := 4
def q11EdgeS002G022082F01LogDown : Rat := ((1042416550655 : Rat) / 1099511627776)
def q11EdgeS002G022082F01LogUp : Rat := ((4071939651 : Rat) / 4294967296)
def q11EdgeS002G022082F01LogY : Rat := ((-57095077121 : Rat) / 2141928178431)
theorem q11EdgeS002G022082F01LogK_exact : logRed q11EdgeS002G022082F01LogArgument = q11EdgeS002G022082F01LogK := by
  have hBridge1 : q11EdgeS002G022082F01LogArgument = N3.frac (383950612780924228940788894033559554854718921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12240595844208593230574604259700330431719481 : Int) * 383950612780924228940788894033559554854718921 + (-185679523534693631633995311033809303586429639 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082F01LogArgument.num = (383950612780924228940788894033559554854718921 : Int) ∧ q11EdgeS002G022082F01LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (12240595844208593230574604259700330431719481) (-185679523534693631633995311033809303586429639) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 383950612780924228940788894033559554854718921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (383950612780924228940788894033559554854718921 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 383950612780924228940788894033559554854718921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404980296004207190668739540817235968400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383950612780924228940788894033559554854718921 : Int) * 1 * (404980296004207190668739540817235968400000000 : Int) = (383950612780924228940788894033559554854718921 : Int) * 25311268500262949416796221301077248025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082F01LogArgument / pow2z (4 : Int)) = N3.frac (383950612780924228940788894033559554854718921) (404980296004207190668739540817235968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (404980296004207190668739540817235968400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404980296004207190668739540817235968399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (383950612780924228940788894033559554854718921 : Int) * 3 ≤ (4 : Int) * 404980296004207190668739540817235968400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468069345674056075852591481168265209035843237 rfl
  have hBridge42 : (q11EdgeS002G022082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (404980296004207190668739540817235968400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404980296004207190668739540817235968399999999 rfl
  have hInt45 : (2 : Int) * 404980296004207190668739540817235968400000000 ≤ (383950612780924228940788894033559554854718921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341891246334358305484887600466206727764156763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G022082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 383950612780924228940788894033559554854718921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G022082F01LogDown_exact : rdn (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK) = q11EdgeS002G022082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogArgument = N3.frac (383950612780924228940788894033559554854718921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404980296004207190668739540817235968400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383950612780924228940788894033559554854718921 : Int) * 1 * (404980296004207190668739540817235968400000000 : Int) = (383950612780924228940788894033559554854718921 : Int) * 25311268500262949416796221301077248025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK) = N3.frac (383950612780924228940788894033559554854718921) (404980296004207190668739540817235968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404980296004207190668739540817235968400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042416550655 : Int) * 404980296004207190668739540817235968400000000 ≤ (383950612780924228940788894033559554854718921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400129979549110325110142579023384721656349696 rfl
  have hInt18 : (383950612780924228940788894033559554854718921 : Int) * 1099511627776 < ((1042416550655 : Int)+1) * 404980296004207190668739540817235968400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4850316455096865558596961793851246743650303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK)) = N3.frac (1042416550655) 1099511627776 := root129_rdn_cert (1042416550655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F01LogDown = N3.frac (1042416550655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042416550655 : Int) * 1099511627776 = (1042416550655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK)) = q11EdgeS002G022082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F01LogUp_exact : rup (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK) = q11EdgeS002G022082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogArgument = N3.frac (383950612780924228940788894033559554854718921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404980296004207190668739540817235968400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383950612780924228940788894033559554854718921 : Int) * 1 * (404980296004207190668739540817235968400000000 : Int) = (383950612780924228940788894033559554854718921 : Int) * 25311268500262949416796221301077248025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK) = N3.frac (383950612780924228940788894033559554854718921) (404980296004207190668739540817235968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404980296004207190668739540817235968400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042416550656 : Int)-1) * 404980296004207190668739540817235968400000000 < (383950612780924228940788894033559554854718921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400129979549110325110142579023384721656349695 rfl
  have hInt18 : (383950612780924228940788894033559554854718921 : Int) * 1099511627776 ≤ (1042416550656 : Int) * 404980296004207190668739540817235968400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4850316455096865558596961793851246743650304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK)) = N3.frac (1042416550656) 1099511627776 := root129_rup_cert (1042416550656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F01LogUp = N3.frac (4071939651) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042416550656 : Int) * 4294967296 = (4071939651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082F01LogArgument / pow2z q11EdgeS002G022082F01LogK)) = q11EdgeS002G022082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F01LogY_exact : logCoordinate q11EdgeS002G022082F01LogDown = q11EdgeS002G022082F01LogY := by
  have hBridge1 : q11EdgeS002G022082F01LogDown = N3.frac (1042416550655) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1042416550655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-57095077121 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082F01LogDown - (1 : Rat)) = N3.frac (-57095077121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1042416550655 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2141928178431 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082F01LogDown + (1 : Rat)) = N3.frac (2141928178431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57095077121 : Int) * 1099511627776 * (2141928178431 : Int) = (-57095077121 : Int) * 1099511627776 * (2141928178431 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082F01LogDown - (1 : Rat)) / (q11EdgeS002G022082F01LogDown + (1 : Rat))) = N3.frac (-57095077121) (2141928178431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082F01LogDown = ((q11EdgeS002G022082F01LogDown - (1 : Rat)) / (q11EdgeS002G022082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082F01LogDown = N3.frac (-57095077121) (2141928178431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt23 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57095077121 : Int) * 2141928178431 = (-57095077121 : Int) * 2141928178431 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082F01LogDown = q11EdgeS002G022082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082F01LogH0 : Rat := ((86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548 : Rat) / 86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265)
def q11EdgeS002G022082F01LogH1 : Rat := ((6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963 : Rat) / 18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865)
def q11EdgeS002G022082F01LogH2 : Rat := ((826605182381339307914184205242440965775442523302433924950133042753614862688 : Rat) / 4130928193391460459602227067607982010009374259135457849196041079724208513465)
def q11EdgeS002G022082F01LogH3 : Rat := ((25740078969282584253110750674986582866986427935039 : Rat) / 180080974810900903670363389678927899475243793451813)
def q11EdgeS002G022082F01LogH4 : Rat := ((623404421822311554921940 : Rat) / 5607379948569351056648819)
def q11EdgeS002G022082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F01LogP1 : Rat := ((3259847831452937648641 : Rat) / 4587856321556741773621761)
def q11EdgeS002G022082F01LogP2 : Rat := ((10626607884228420184206360408898437969146881 : Rat) / 21048425627248157571860655936498066172431092741121)
def q11EdgeS002G022082F01LogP3 : Rat := ((34641124667102705434154057022132419081334558734988294584899038721 : Rat) / 96567152572787387367324788593433345688530826836932780890297064201345134081)
def q11EdgeS002G022082F01LogP4 : Rat := ((112924795125145620916756259388844076977626766272030572278651082334579667895670952028161 : Rat) / 443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641)
def q11EdgeS002G022082F01LogP5 : Rat := ((368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201 : Rat) / 2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801)
def q11EdgeS002G022082F01LogP6 : Rat := ((1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841 : Rat) / 9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561)
theorem q11EdgeS002G022082F01LogH6_exact : hsum (q11EdgeS002G022082F01LogY ^ 2) 6 0 = q11EdgeS002G022082F01LogH6 := by
  have hBridge1 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt2 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge6 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge8 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082F01LogH5_exact : hsum (q11EdgeS002G022082F01LogY ^ 2) 5 1 = q11EdgeS002G022082F01LogH5 := by
  have hBridge1 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt2 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge6 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge8 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3259847831452937648641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4587856321556741773621761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH6)) = q11EdgeS002G022082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 5 0 q11EdgeS002G022082F01LogH6 q11EdgeS002G022082F01LogH5 q11EdgeS002G022082F01LogH6_exact hBridge32
theorem q11EdgeS002G022082F01LogH4_exact : hsum (q11EdgeS002G022082F01LogY ^ 2) 4 2 = q11EdgeS002G022082F01LogH4 := by
  have hBridge1 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt2 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge6 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge8 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogH4 = N3.frac (623404421822311554921940) (5607379948569351056648819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50466419537124159509839371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3259847831452937648641 : Int) * (1 : Int) * (50466419537124159509839371 : Int) = (3259847831452937648641 : Int) * 4587856321556741773621761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH5) = N3.frac (3259847831452937648641) (50466419537124159509839371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50466419537124159509839371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5607379948569351056648819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50466419537124159509839371 + (3259847831452937648641 : Int) * 9) * (5607379948569351056648819 : Int) = (623404421822311554921940 : Int) * 9 * 50466419537124159509839371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH5)) = N3.frac (623404421822311554921940) (5607379948569351056648819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5607379948569351056648819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5607379948569351056648819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623404421822311554921940 : Int) * 5607379948569351056648819 = (623404421822311554921940 : Int) * 5607379948569351056648819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH5)) = q11EdgeS002G022082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 4 1 q11EdgeS002G022082F01LogH5 q11EdgeS002G022082F01LogH4 q11EdgeS002G022082F01LogH5_exact hBridge32
theorem q11EdgeS002G022082F01LogH3_exact : hsum (q11EdgeS002G022082F01LogY ^ 2) 3 3 = q11EdgeS002G022082F01LogH3 := by
  have hBridge1 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt2 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge6 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge8 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogH3 = N3.frac (25740078969282584253110750674986582866986427935039) (180080974810900903670363389678927899475243793451813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F01LogH4 = N3.frac (623404421822311554921940) (5607379948569351056648819) := rfl
  have hInt19 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5607379948569351056648819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25725853544414414810051912811275414210749113350259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3259847831452937648641 : Int) * (623404421822311554921940 : Int) * (25725853544414414810051912811275414210749113350259 : Int) = (2032203552595634722691123387309808033902083540 : Int) * 4587856321556741773621761 * 5607379948569351056648819 := rfl
  have hBridge23 : ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH4) = N3.frac (2032203552595634722691123387309808033902083540) (25725853544414414810051912811275414210749113350259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25725853544414414810051912811275414210749113350259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180080974810900903670363389678927899475243793451813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25725853544414414810051912811275414210749113350259 + (2032203552595634722691123387309808033902083540 : Int) * 7) * (180080974810900903670363389678927899475243793451813 : Int) = (25740078969282584253110750674986582866986427935039 : Int) * 7 * 25725853544414414810051912811275414210749113350259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH4)) = N3.frac (25740078969282584253110750674986582866986427935039) (180080974810900903670363389678927899475243793451813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180080974810900903670363389678927899475243793451813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180080974810900903670363389678927899475243793451813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25740078969282584253110750674986582866986427935039 : Int) * 180080974810900903670363389678927899475243793451813 = (25740078969282584253110750674986582866986427935039 : Int) * 180080974810900903670363389678927899475243793451813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH4)) = q11EdgeS002G022082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 3 2 q11EdgeS002G022082F01LogH4 q11EdgeS002G022082F01LogH3 q11EdgeS002G022082F01LogH4_exact hBridge32
theorem q11EdgeS002G022082F01LogH2_exact : hsum (q11EdgeS002G022082F01LogY ^ 2) 2 4 = q11EdgeS002G022082F01LogH2 := by
  have hBridge1 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt2 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge6 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge8 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogH2 = N3.frac (826605182381339307914184205242440965775442523302433924950133042753614862688) (4130928193391460459602227067607982010009374259135457849196041079724208513465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F01LogH3 = N3.frac (25740078969282584253110750674986582866986427935039) (180080974810900903670363389678927899475243793451813) := rfl
  have hInt19 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180080974810900903670363389678927899475243793451813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826185638678292091920445413521596402001874851827091569839208215944841702693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3259847831452937648641 : Int) * (25740078969282584253110750674986582866986427935039 : Int) * (826185638678292091920445413521596402001874851827091569839208215944841702693 : Int) = (83908740609443198747758344168912754713534295068471022184965361754631999 : Int) * 4587856321556741773621761 * 180080974810900903670363389678927899475243793451813 := rfl
  have hBridge23 : ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH3) = N3.frac (83908740609443198747758344168912754713534295068471022184965361754631999) (826185638678292091920445413521596402001874851827091569839208215944841702693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826185638678292091920445413521596402001874851827091569839208215944841702693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4130928193391460459602227067607982010009374259135457849196041079724208513465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 826185638678292091920445413521596402001874851827091569839208215944841702693 + (83908740609443198747758344168912754713534295068471022184965361754631999 : Int) * 5) * (4130928193391460459602227067607982010009374259135457849196041079724208513465 : Int) = (826605182381339307914184205242440965775442523302433924950133042753614862688 : Int) * 5 * 826185638678292091920445413521596402001874851827091569839208215944841702693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH3)) = N3.frac (826605182381339307914184205242440965775442523302433924950133042753614862688) (4130928193391460459602227067607982010009374259135457849196041079724208513465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4130928193391460459602227067607982010009374259135457849196041079724208513465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4130928193391460459602227067607982010009374259135457849196041079724208513465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (826605182381339307914184205242440965775442523302433924950133042753614862688 : Int) * 4130928193391460459602227067607982010009374259135457849196041079724208513465 = (826605182381339307914184205242440965775442523302433924950133042753614862688 : Int) * 4130928193391460459602227067607982010009374259135457849196041079724208513465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH3)) = q11EdgeS002G022082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 2 3 q11EdgeS002G022082F01LogH3 q11EdgeS002G022082F01LogH2 q11EdgeS002G022082F01LogH3_exact hBridge32
theorem q11EdgeS002G022082F01LogH1_exact : hsum (q11EdgeS002G022082F01LogY ^ 2) 1 5 = q11EdgeS002G022082F01LogH1 := by
  have hBridge1 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt2 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge6 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge8 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogH1 = N3.frac (6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963) (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F01LogH2 = N3.frac (826605182381339307914184205242440965775442523302433924950133042753614862688) (4130928193391460459602227067607982010009374259135457849196041079724208513465) := rfl
  have hInt19 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4130928193391460459602227067607982010009374259135457849196041079724208513465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3259847831452937648641 : Int) * (826605182381339307914184205242440965775442523302433924950133042753614862688 : Int) * (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) = (2694607111253568965441363302717066887562874099030188278995356254660983601107780669536812804807008 : Int) * 4587856321556741773621761 * 4130928193391460459602227067607982010009374259135457849196041079724208513465 := rfl
  have hBridge23 : ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH2) = N3.frac (2694607111253568965441363302717066887562874099030188278995356254660983601107780669536812804807008) (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 + (2694607111253568965441363302717066887562874099030188278995356254660983601107780669536812804807008 : Int) * 3) * (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) = (6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963 : Int) * 3 * 18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH2)) = N3.frac (6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963) (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963 : Int) * 18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 = (6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963 : Int) * 18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH2)) = q11EdgeS002G022082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 1 4 q11EdgeS002G022082F01LogH2 q11EdgeS002G022082F01LogH1 q11EdgeS002G022082F01LogH2_exact hBridge32
theorem q11EdgeS002G022082F01LogH0_exact : hsum (q11EdgeS002G022082F01LogY ^ 2) 0 6 = q11EdgeS002G022082F01LogH0 := by
  have hBridge1 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt2 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge6 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge8 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F01LogH0 = N3.frac (86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548) (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F01LogH1 = N3.frac (6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963) (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865) := rfl
  have hInt19 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3259847831452937648641 : Int) * (6320062949093914430998955103833444144843293554438040709225727567804949953035402366950737507133310963 : Int) * (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) = (20602443499249854824617244642356956846285306524593057837824466990265608575730034197565166275194863666145839085106287351283 : Int) * 4587856321556741773621761 * 18952105025947982586100541221592181233867192041017031562840196634650866908302883758843602082985511865 := rfl
  have hBridge23 : ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH1) = N3.frac (20602443499249854824617244642356956846285306524593057837824466990265608575730034197565166275194863666145839085106287351283) (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 + (20602443499249854824617244642356956846285306524593057837824466990265608575730034197565166275194863666145839085106287351283 : Int) * 1) * (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) = (86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548 : Int) * 1 * 86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH1)) = N3.frac (86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548) (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548 : Int) * 86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 = (86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548 : Int) * 86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F01LogY ^ 2) * q11EdgeS002G022082F01LogH1)) = q11EdgeS002G022082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 0 5 q11EdgeS002G022082F01LogH1 q11EdgeS002G022082F01LogH0 q11EdgeS002G022082F01LogH1_exact hBridge32
theorem q11EdgeS002G022082F01LogP0_exact : (q11EdgeS002G022082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F01LogP0 := by
  have hBridge1 : q11EdgeS002G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082F01LogP1_exact : (q11EdgeS002G022082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F01LogP1 := by
  have hBridge1 : q11EdgeS002G022082F01LogP1 = N3.frac (3259847831452937648641) (4587856321556741773621761) := rfl
  have hBridge2 : q11EdgeS002G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt4 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge8 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge10 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3259847831452937648641 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 1 * 4587856321556741773621761 := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogP0 * (q11EdgeS002G022082F01LogY ^ 2)) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3259847831452937648641 : Int) * 4587856321556741773621761 = (3259847831452937648641 : Int) * 4587856321556741773621761 := rfl
  have hBridge19 : (q11EdgeS002G022082F01LogP0 * (q11EdgeS002G022082F01LogY ^ 2)) = q11EdgeS002G022082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 0 q11EdgeS002G022082F01LogP0 q11EdgeS002G022082F01LogP1 q11EdgeS002G022082F01LogP0_exact hBridge19
theorem q11EdgeS002G022082F01LogP2_exact : (q11EdgeS002G022082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F01LogP2 := by
  have hBridge1 : q11EdgeS002G022082F01LogP2 = N3.frac (10626607884228420184206360408898437969146881) (21048425627248157571860655936498066172431092741121) := rfl
  have hBridge2 : q11EdgeS002G022082F01LogP1 = N3.frac (3259847831452937648641) (4587856321556741773621761) := rfl
  have hBridge3 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt4 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge8 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge10 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge9.trans hBridge8
  have hInt11 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21048425627248157571860655936498066172431092741121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3259847831452937648641 : Int) * (3259847831452937648641 : Int) * (21048425627248157571860655936498066172431092741121 : Int) = (10626607884228420184206360408898437969146881 : Int) * 4587856321556741773621761 * 4587856321556741773621761 := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogP1 * (q11EdgeS002G022082F01LogY ^ 2)) = N3.frac (10626607884228420184206360408898437969146881) (21048425627248157571860655936498066172431092741121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21048425627248157571860655936498066172431092741121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21048425627248157571860655936498066172431092741121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10626607884228420184206360408898437969146881 : Int) * 21048425627248157571860655936498066172431092741121 = (10626607884228420184206360408898437969146881 : Int) * 21048425627248157571860655936498066172431092741121 := rfl
  have hBridge19 : (q11EdgeS002G022082F01LogP1 * (q11EdgeS002G022082F01LogY ^ 2)) = q11EdgeS002G022082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 1 q11EdgeS002G022082F01LogP1 q11EdgeS002G022082F01LogP2 q11EdgeS002G022082F01LogP1_exact hBridge19
theorem q11EdgeS002G022082F01LogP3_exact : (q11EdgeS002G022082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F01LogP3 := by
  have hBridge1 : q11EdgeS002G022082F01LogP3 = N3.frac (34641124667102705434154057022132419081334558734988294584899038721) (96567152572787387367324788593433345688530826836932780890297064201345134081) := rfl
  have hBridge2 : q11EdgeS002G022082F01LogP2 = N3.frac (10626607884228420184206360408898437969146881) (21048425627248157571860655936498066172431092741121) := rfl
  have hBridge3 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt4 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge8 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge10 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge9.trans hBridge8
  have hInt11 : (21048425627248157571860655936498066172431092741121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96567152572787387367324788593433345688530826836932780890297064201345134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10626607884228420184206360408898437969146881 : Int) * (3259847831452937648641 : Int) * (96567152572787387367324788593433345688530826836932780890297064201345134081 : Int) = (34641124667102705434154057022132419081334558734988294584899038721 : Int) * 21048425627248157571860655936498066172431092741121 * 4587856321556741773621761 := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogP2 * (q11EdgeS002G022082F01LogY ^ 2)) = N3.frac (34641124667102705434154057022132419081334558734988294584899038721) (96567152572787387367324788593433345688530826836932780890297064201345134081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96567152572787387367324788593433345688530826836932780890297064201345134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96567152572787387367324788593433345688530826836932780890297064201345134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34641124667102705434154057022132419081334558734988294584899038721 : Int) * 96567152572787387367324788593433345688530826836932780890297064201345134081 = (34641124667102705434154057022132419081334558734988294584899038721 : Int) * 96567152572787387367324788593433345688530826836932780890297064201345134081 := rfl
  have hBridge19 : (q11EdgeS002G022082F01LogP2 * (q11EdgeS002G022082F01LogY ^ 2)) = q11EdgeS002G022082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 2 q11EdgeS002G022082F01LogP2 q11EdgeS002G022082F01LogP3 q11EdgeS002G022082F01LogP2_exact hBridge19
theorem q11EdgeS002G022082F01LogP4_exact : (q11EdgeS002G022082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F01LogP4 := by
  have hBridge1 : q11EdgeS002G022082F01LogP4 = N3.frac (112924795125145620916756259388844076977626766272030572278651082334579667895670952028161) (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641) := rfl
  have hBridge2 : q11EdgeS002G022082F01LogP3 = N3.frac (34641124667102705434154057022132419081334558734988294584899038721) (96567152572787387367324788593433345688530826836932780890297064201345134081) := rfl
  have hBridge3 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt4 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge8 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge10 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge9.trans hBridge8
  have hInt11 : (96567152572787387367324788593433345688530826836932780890297064201345134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34641124667102705434154057022132419081334558734988294584899038721 : Int) * (3259847831452937648641 : Int) * (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 : Int) = (112924795125145620916756259388844076977626766272030572278651082334579667895670952028161 : Int) * 96567152572787387367324788593433345688530826836932780890297064201345134081 * 4587856321556741773621761 := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogP3 * (q11EdgeS002G022082F01LogY ^ 2)) = N3.frac (112924795125145620916756259388844076977626766272030572278651082334579667895670952028161) (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112924795125145620916756259388844076977626766272030572278651082334579667895670952028161 : Int) * 443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 = (112924795125145620916756259388844076977626766272030572278651082334579667895670952028161 : Int) * 443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 := rfl
  have hBridge19 : (q11EdgeS002G022082F01LogP3 * (q11EdgeS002G022082F01LogY ^ 2)) = q11EdgeS002G022082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 3 q11EdgeS002G022082F01LogP3 q11EdgeS002G022082F01LogP4 q11EdgeS002G022082F01LogP3_exact hBridge19
theorem q11EdgeS002G022082F01LogP5_exact : (q11EdgeS002G022082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F01LogP5 := by
  have hBridge1 : q11EdgeS002G022082F01LogP5 = N3.frac (368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201) (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801) := rfl
  have hBridge2 : q11EdgeS002G022082F01LogP4 = N3.frac (112924795125145620916756259388844076977626766272030572278651082334579667895670952028161) (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641) := rfl
  have hBridge3 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt4 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge8 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge10 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge9.trans hBridge8
  have hInt11 : (443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112924795125145620916756259388844076977626766272030572278651082334579667895670952028161 : Int) * (3259847831452937648641 : Int) * (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 : Int) = (368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201 : Int) * 443036221385796995519233431154102937934557736023774763806653947303526758895392087869071217524336641 * 4587856321556741773621761 := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogP4 * (q11EdgeS002G022082F01LogY ^ 2)) = N3.frac (368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201) (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201 : Int) * 2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 = (368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201 : Int) * 2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 := rfl
  have hBridge19 : (q11EdgeS002G022082F01LogP4 * (q11EdgeS002G022082F01LogY ^ 2)) = q11EdgeS002G022082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 4 q11EdgeS002G022082F01LogP4 q11EdgeS002G022082F01LogP5 q11EdgeS002G022082F01LogP4_exact hBridge19
theorem q11EdgeS002G022082F01LogP6_exact : (q11EdgeS002G022082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F01LogP6 := by
  have hBridge1 : q11EdgeS002G022082F01LogP6 = N3.frac (1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841) (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561) := rfl
  have hBridge2 : q11EdgeS002G022082F01LogP5 = N3.frac (368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201) (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801) := rfl
  have hBridge3 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hInt4 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge8 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge10 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge9.trans hBridge8
  have hInt11 : (2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (368117648505973217081886240595150276857215365492649086488007471126539765362297494880457564283472153355379201 : Int) * (3259847831452937648641 : Int) * (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 : Int) = (1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841 : Int) * 2032586528963440897188735554543375090680374196834125285128510218658337115129270589933258019386150211197087202438353567244801 * 4587856321556741773621761 := rfl
  have hBridge15 : (q11EdgeS002G022082F01LogP5 * (q11EdgeS002G022082F01LogY ^ 2)) = N3.frac (1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841) (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841 : Int) * 9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 = (1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841 : Int) * 9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 := rfl
  have hBridge19 : (q11EdgeS002G022082F01LogP5 * (q11EdgeS002G022082F01LogY ^ 2)) = q11EdgeS002G022082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01LogY ^ 2) 5 q11EdgeS002G022082F01LogP5 q11EdgeS002G022082F01LogP6 q11EdgeS002G022082F01LogP5_exact hBridge19
def q11EdgeS002G022082F01LogPositive : QI := ⟨((2989862650791 : Rat) / 1099511627776), ((1494931325397 : Rat) / 549755813888)⟩
theorem q11EdgeS002G022082F01LogPositive_exact : logPos q11EdgeS002G022082F01LogArgument q11EdgeS002G022082F01LogK = q11EdgeS002G022082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082F01LogArgument q11EdgeS002G022082F01LogK q11EdgeS002G022082F01LogDown q11EdgeS002G022082F01LogUp q11EdgeS002G022082F01LogY q11EdgeS002G022082F01LogH0 q11EdgeS002G022082F01LogP6 q11EdgeS002G022082F01LogPositive
    q11EdgeS002G022082F01LogDown_exact q11EdgeS002G022082F01LogUp_exact q11EdgeS002G022082F01LogY_exact q11EdgeS002G022082F01LogH0_exact q11EdgeS002G022082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F01LogDown = N3.frac (1042416550655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082F01LogUp = N3.frac (4071939651) (4294967296) := rfl
  have hBridge6 : q11EdgeS002G022082F01LogY = N3.frac (-57095077121) (2141928178431) := rfl
  have hBridge7 : q11EdgeS002G022082F01LogH0 = N3.frac (86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548) (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265) := rfl
  have hBridge8 : q11EdgeS002G022082F01LogP6 = N3.frac (1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841) (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1042416550655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042416550654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2141928178431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141928178430 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57095077121 : Int) * 1 < (0 : Int) * 2141928178431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57095077120 rfl
  have hBridge16 : q11EdgeS002G022082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082F01LogY) = N3.frac (57095077121) (2141928178431) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57095077121) (2141928178431))
  have hInt18 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57095077121 : Int) * (86970137293601999345676082633442291391506737059984396921668539376263575533550083048009158217793842787097098387836897775045548 : Int) * (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 : Int) = (-4965566696002164372521167475841556400701031556830877945299340251687194081911250714542037633959230368408258416168872446835618872347707308 : Int) * 2141928178431 * 86949534850102749490851465388799934434660451753459803863830714909273309924974353013811593051518647923430952548751791487694265 := rfl
  have hBridge22 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0) = N3.frac (-4965566696002164372521167475841556400701031556830877945299340251687194081911250714542037633959230368408258416168872446835618872347707308) (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4965566696002164372521167475841556400701031556830877945299340251687194081911250714542037633959230368408258416168872446835618872347707308 : Int) * (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 : Int) = (-9931133392004328745042334951683112801402063113661755890598680503374388163822501429084075267918460736816516832337744893671237744695414616 : Int) * 1 * 186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) = N3.frac (-9931133392004328745042334951683112801402063113661755890598680503374388163822501429084075267918460736816516832337744893671237744695414616) (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19973940684216863796828033376285669009072818755189475662149802862668194346563050422056725003577305312522142397118808683645069936124774731163591542585985784833791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57095077121 : Int) * (1200007518201751524386028646381236588500261572728831657973238450067660529268830038556576080021698952813170241682349444749857315841 : Int) * (19973940684216863796828033376285669009072818755189475662149802862668194346563050422056725003577305312522142397118808683645069936124774731163591542585985784833791 : Int) = (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761 : Int) * 2141928178431 * 9325214956015997727252056514025669002393485210108610624288164943129103956385976736916698347840778218943047578112749949302209846541139386095867714561 := rfl
  have hBridge32 : ((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) = N3.frac (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761) (19973940684216863796828033376285669009072818755189475662149802862668194346563050422056725003577305312522142397118808683645069936124774731163591542585985784833791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2141928178431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57095077121 : Int) * (-57095077121 : Int) * (4587856321556741773621761 : Int) = (3259847831452937648641 : Int) * 2141928178431 * 2141928178431 := rfl
  have hBridge37 : (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) = N3.frac (3259847831452937648641) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082F01LogY ^ 2) = (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogY) := pow_two q11EdgeS002G022082F01LogY
  have hBridge39 : (q11EdgeS002G022082F01LogY ^ 2) = N3.frac (3259847831452937648641) (4587856321556741773621761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4587856321556741773621761 - (3259847831452937648641 : Int) * 1) * (4587856321556741773621761 : Int) = (4584596473725288835973120 : Int) * 1 * 4587856321556741773621761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2)) = N3.frac (4584596473725288835973120) (4587856321556741773621761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19973940684216863796828033376285669009072818755189475662149802862668194346563050422056725003577305312522142397118808683645069936124774731163591542585985784833791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4587856321556741773621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19959748433487677866363349895084919539170636185929712409873668432628398576598726234597938350245552854464536919862158894077575349400782744869926825245861971230720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4584596473725288835973120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761 : Int) * 4587856321556741773621761 * (19959748433487677866363349895084919539170636185929712409873668432628398576598726234597938350245552854464536919862158894077575349400782744869926825245861971230720 : Int) = (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761 : Int) * 19973940684216863796828033376285669009072818755189475662149802862668194346563050422056725003577305312522142397118808683645069936124774731163591542585985784833791 * (4584596473725288835973120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))) = N3.frac (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761) (19959748433487677866363349895084919539170636185929712409873668432628398576598726234597938350245552854464536919862158894077575349400782744869926825245861971230720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19959748433487677866363349895084919539170636185929712409873668432628398576598726234597938350245552854464536919862158894077575349400782744869926825245861971230720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761 : Int) * (9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 : Int) = (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761 : Int) * 1 * 19959748433487677866363349895084919539170636185929712409873668432628398576598726234597938350245552854464536919862158894077575349400782744869926825245861971230720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2)))) = N3.frac (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761) (9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G022082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G022082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G022082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((4071939651 : Int) * 1099511627776 - (1042416550655 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G022082F01LogUp - q11EdgeS002G022082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042416550655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1042416550655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1042416550655 : Int) = (1 : Int) * 1099511627776 * (1042416550655 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082F01LogUp - q11EdgeS002G022082F01LogDown) / q11EdgeS002G022082F01LogDown) = N3.frac (1) (1042416550655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (153690062937855119570997794192153880451613898631658785556027246931238669039810192006404125296890756979376934282938623484397330190386027135498436554393137178476544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9931133392004328745042334951683112801402063113661755890598680503374388163822501429084075267918460736816516832337744893671237744695414616 : Int) * 9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 - (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761 : Int) * 186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215) * (153690062937855119570997794192153880451613898631658785556027246931238669039810192006404125296890756979376934282938623484397330190386027135498436554393137178476544 : Int) = (-8195443043234132186801280984250103644583854923239059737125096573604548108822876096113917262199956268199619491017722019337327558660847747923233741809744991197865 : Int) * 186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 * 9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) = N3.frac (-8195443043234132186801280984250103644583854923239059737125096573604548108822876096113917262199956268199619491017722019337327558660847747923233741809744991197865) (153690062937855119570997794192153880451613898631658785556027246931238669039810192006404125296890756979376934282938623484397330190386027135498436554393137178476544) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (153690062937855119570997794192153880451613898631658785556027246931238669039810192006404125296890756979376934282938623484397330190386027135498436554393137178476544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8195443043234132186801280984250103644583854923239059737125096573604548108822876096113917262199956268199619491017722019337327558660847747923233741809744991197865 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 153690062937855119570997794192153880451613898631658785556027246931238669039810192006404125296890756979376934282938623484397330190386027135498436554393137178476544) * (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 : Int) = (199281641091625763280019950017832196461291173358319383931018058128903822892927405469972340256371764919630560278652893507748401798859885422931347350490786819046240745180692258371 : Int) * 153690062937855119570997794192153880451613898631658785556027246931238669039810192006404125296890756979376934282938623484397330190386027135498436554393137178476544 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) + ((q11EdgeS002G022082F01LogK : Rat) * L2.lo)) = N3.frac (199281641091625763280019950017832196461291173358319383931018058128903822892927405469972340256371764919630560278652893507748401798859885422931347350490786819046240745180692258371) (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9931133392004328745042334951683112801402063113661755890598680503374388163822501429084075267918460736816516832337744893671237744695414616 : Int) * 9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 + (68514521797508814522099617740051940587769376223625393932208343860735585586651528792829114810542769064312894853355950332464632001687949973761 : Int) * 186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215) * (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 : Int) = (-40977215216170660923455168564434160786515933484227299835108998929584429878554295526016306130655445906902413774265023660782451985887422388416615380788780660030131 : Int) * 186239658796903334850124191959419286752724493214283717592033458751368254157526429225266220489069594284862480956551121463984908583695398215 * 9979874216743838933181674947542459769585318092964856204936834216314199288299363117298969175122776427232268459931079447038787674700391372434963412622930985615360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) = N3.frac (-40977215216170660923455168564434160786515933484227299835108998929584429878554295526016306130655445906902413774265023660782451985887422388416615380788780660030131) (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042416550655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40977215216170660923455168564434160786515933484227299835108998929584429878554295526016306130655445906902413774265023660782451985887422388416615380788780660030131 : Int) * 1042416550655 + (1 : Int) * 768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720) * (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 : Int) = (-40977215215433479310014340479873102565046525436939862560456152605451796055396635384270874741266277952465630537524594269720201615556854768029728445499734030678707 : Int) * 768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 * 1042416550655 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) + ((q11EdgeS002G022082F01LogUp - q11EdgeS002G022082F01LogDown) / q11EdgeS002G022082F01LogDown)) = N3.frac (-40977215215433479310014340479873102565046525436939862560456152605451796055396635384270874741266277952465630537524594269720201615556854768029728445499734030678707) (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40977215215433479310014340479873102565046525436939862560456152605451796055396635384270874741266277952465630537524594269720201615556854768029728445499734030678707 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720) * (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 : Int) = (199281641091696066398445878677284112016224025632555921266814567703336588872678829309057297851293802733643140141581458625255761767370146619189356962322138239259996041037917938109 : Int) * 768450314689275597854988970960769402258069493158293927780136234656193345199050960032020626484453784896884671414693117421986650951930135677492182771965685892382720 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) + ((q11EdgeS002G022082F01LogUp - q11EdgeS002G022082F01LogDown) / q11EdgeS002G022082F01LogDown)) + ((q11EdgeS002G022082F01LogK : Rat) * L2.hi)) = N3.frac (199281641091696066398445878677284112016224025632555921266814567703336588872678829309057297851293802733643140141581458625255761767370146619189356962322138239259996041037917938109) (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989862650791 : Int) * 73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 ≤ (199281641091625763280019950017832196461291173358319383931018058128903822892927405469972340256371764919630560278652893507748401798859885422931347350490786819046240745180692258371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69877266399520359661424580906189231601822370631151896885813691860367493427130422281937614578173186028387843211083982762875452127896086606620294971396126795198172248019772112896 rfl
  have hInt115 : (199281641091625763280019950017832196461291173358319383931018058128903822892927405469972340256371764919630560278652893507748401798859885422931347350490786819046240745180692258371 : Int) * 1099511627776 < ((2989862650791 : Int)+1) * 73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3407866455825900204812007663525257596678214272402440404009481152956609470423113182541891579172946717057853754581178124078536038143393190503822190542129076801827751980227887103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) + ((q11EdgeS002G022082F01LogK : Rat) * L2.lo))) = N3.frac (2989862650791) 1099511627776 := root129_rdn_cert (2989862650791 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989862650794 : Int)-1) * 73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 < (199281641091696066398445878677284112016224025632555921266814567703336588872678829309057297851293802733643140141581458625255761767370146619189356962322138239259996041037917938109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606096867049559167376643572275003629179914559461777989906900100282768798016166901642430963477347767282040038283735626064865452390275394915169076635090264916848668136213315583 rfl
  have hInt119 : (199281641091696066398445878677284112016224025632555921266814567703336588872678829309057297851293802733643140141581458625255761767370146619189356962322138239259996041037917938109 : Int) * 1099511627776 ≤ (2989862650794 : Int) * 73285132855346259866236588569714489198500584903554337289823173013324102897553535464479506157346132745445696965665160886953988166039479797124117161938255872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72679035988296700698859944997439485569320670344092559299916272913041334099537368562837075193868784978163656927381425260889122713649204402208948085303165607083151331863786684416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) + ((q11EdgeS002G022082F01LogUp - q11EdgeS002G022082F01LogDown) / q11EdgeS002G022082F01LogDown)) + ((q11EdgeS002G022082F01LogK : Rat) * L2.hi))) = N3.frac (2989862650794) 1099511627776 := root129_rup_cert (2989862650794 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082F01LogPositive.lo = N3.frac (2989862650791) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G022082F01LogPositive.hi = N3.frac (1494931325397) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989862650791 : Int) * 1099511627776 = (2989862650791 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) + ((q11EdgeS002G022082F01LogK : Rat) * L2.lo))) = q11EdgeS002G022082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989862650794 : Int) * 549755813888 = (1494931325397 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082F01LogY * q11EdgeS002G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F01LogY) * q11EdgeS002G022082F01LogP6) / ((1 : Rat) - (q11EdgeS002G022082F01LogY ^ 2))))) + ((q11EdgeS002G022082F01LogUp - q11EdgeS002G022082F01LogDown) / q11EdgeS002G022082F01LogDown)) + ((q11EdgeS002G022082F01LogK : Rat) * L2.hi))) = q11EdgeS002G022082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082F01LogValue : QI := ⟨((2989862650791 : Rat) / 1099511627776), ((1494931325397 : Rat) / 549755813888)⟩
theorem q11EdgeS002G022082F01LogValue_exact : logI q11EdgeS002G022082F01LogArgument = q11EdgeS002G022082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082F01LogArgument q11EdgeS002G022082F01LogK q11EdgeS002G022082F01LogPositive q11EdgeS002G022082F01LogValue q11EdgeS002G022082F01LogK_exact q11EdgeS002G022082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F01LogArgument = N3.frac (383950612780924228940788894033559554854718921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (383950612780924228940788894033559554854718921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383950612780924228940788894033559554854718920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F01LogPositive.lo = N3.frac (2989862650791) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G022082F01LogPositive.hi = N3.frac (1494931325397) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G022082F01LogValue.lo = N3.frac (2989862650791) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G022082F01LogValue.hi = N3.frac (1494931325397) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2989862650791 : Int) * 1099511627776 = (2989862650791 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G022082F01LogPositive.lo = q11EdgeS002G022082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1494931325397 : Int) * 549755813888 = (1494931325397 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G022082F01LogPositive.hi = q11EdgeS002G022082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082F01AtanMagnitude : Rat := ((19573885050506290474589 : Rat) / 902018187450000000000)
def q11EdgeS002G022082F01AtanReduced : Rat := ((902018187450000000000 : Rat) / 19573885050506290474589)
def q11EdgeS002G022082F01AtanRatio : Rat := ((902018187450000000000 : Rat) / 19573885050506290474589)
def q11EdgeS002G022082F01AtanDown : Rat := ((50668504643 : Rat) / 1099511627776)
def q11EdgeS002G022082F01AtanUp : Rat := ((12667126161 : Rat) / 274877906944)
def q11EdgeS002G022082F01AtanIndex : Nat := 0
theorem q11EdgeS002G022082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082F01AtanArgument = q11EdgeS002G022082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082F01AtanArgument = N3.frac (19573885050506290474589) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (19573885050506290474589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19573885050506290474589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082F01AtanMagnitude = N3.frac (19573885050506290474589) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19573885050506290474589 : Int) * 902018187450000000000 = (19573885050506290474589 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082F01AtanArgument = q11EdgeS002G022082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082F01AtanMagnitude = q11EdgeS002G022082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G022082F01AtanMagnitude = N3.frac (19573885050506290474589) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (19573885050506290474589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18671866863056290474588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (19573885050506290474589 : Int) = (902018187450000000000 : Int) * 1 * (19573885050506290474589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082F01AtanMagnitude) = N3.frac (902018187450000000000) (19573885050506290474589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082F01AtanReduced = N3.frac (902018187450000000000) (19573885050506290474589) := rfl
  have hInt14 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 19573885050506290474589 = (902018187450000000000 : Int) * 19573885050506290474589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082F01AtanMagnitude) = q11EdgeS002G022082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082F01AtanIndex_exact : atIdx q11EdgeS002G022082F01AtanReduced = q11EdgeS002G022082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G022082F01AtanReduced = N3.frac (902018187450000000000) (19573885050506290474589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19573885050506290474589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19573885050506290474588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (902018187450000000000 : Int) * 8 < (1 : Int) * 19573885050506290474589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12357739550906290474588 rfl
  have hBridge13 : q11EdgeS002G022082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082F01AtanIndex]
theorem q11EdgeS002G022082F01AtanRatio_exact : (q11EdgeS002G022082F01AtanReduced - (q11EdgeS002G022082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082F01AtanReduced * ((q11EdgeS002G022082F01AtanIndex : Rat) / 4)) = q11EdgeS002G022082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G022082F01AtanReduced = N3.frac (902018187450000000000) (19573885050506290474589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 1 - (0 : Int) * 19573885050506290474589) * (19573885050506290474589 : Int) = (902018187450000000000 : Int) * 19573885050506290474589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082F01AtanReduced - ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (902018187450000000000) (19573885050506290474589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19573885050506290474589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082F01AtanReduced * ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082F01AtanReduced * ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (902018187450000000000 : Int) * 1 * (19573885050506290474589 : Int) = (902018187450000000000 : Int) * 19573885050506290474589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F01AtanReduced - ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F01AtanReduced * ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (902018187450000000000) (19573885050506290474589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082F01AtanRatio = N3.frac (902018187450000000000) (19573885050506290474589) := rfl
  have hInt35 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19573885050506290474589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (902018187450000000000 : Int) * 19573885050506290474589 = (902018187450000000000 : Int) * 19573885050506290474589 := rfl
  have hBridge38 : ((q11EdgeS002G022082F01AtanReduced - ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F01AtanReduced * ((q11EdgeS002G022082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082F01AtanDown_exact : rdn q11EdgeS002G022082F01AtanRatio = q11EdgeS002G022082F01AtanDown := by
  have hBridge1 : q11EdgeS002G022082F01AtanRatio = N3.frac (902018187450000000000) (19573885050506290474589) := rfl
  have hInt2 : 0 < (19573885050506290474589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50668504643 : Int) * 19573885050506290474589 ≤ (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3580326198780579983273 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 < ((50668504643 : Int)+1) * 19573885050506290474589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15993558851725710491315 rfl
  have hBridge5 : (rdn q11EdgeS002G022082F01AtanRatio) = N3.frac (50668504643) 1099511627776 := root129_rdn_cert (50668504643 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50668504643 : Int) * 1099511627776 = (50668504643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082F01AtanRatio) = q11EdgeS002G022082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082F01AtanUp_exact : rup q11EdgeS002G022082F01AtanRatio = q11EdgeS002G022082F01AtanUp := by
  have hBridge1 : q11EdgeS002G022082F01AtanRatio = N3.frac (902018187450000000000) (19573885050506290474589) := rfl
  have hInt2 : 0 < (19573885050506290474589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50668504644 : Int)-1) * 19573885050506290474589 < (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3580326198780579983272 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 ≤ (50668504644 : Int) * 19573885050506290474589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15993558851725710491316 rfl
  have hBridge5 : (rup q11EdgeS002G022082F01AtanRatio) = N3.frac (50668504644) 1099511627776 := root129_rup_cert (50668504644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F01AtanUp = N3.frac (12667126161) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50668504644 : Int) * 274877906944 = (12667126161 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082F01AtanRatio) = q11EdgeS002G022082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082F01AtanH0 : Rat := ((8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G022082F01AtanH1 : Rat := ((2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G022082F01AtanH2 : Rat := ((1222570784157087502557041777784080306868255490029448921303440498053451385213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G022082F01AtanH3 : Rat := ((144450094580479656274563207782990419379209898086639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G022082F01AtanH4 : Rat := ((13275078339496101508750895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F01AtanP1 : Rat := ((2567297362757712557449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082F01AtanP2 : Rat := ((6591015748822705944360310618791904125387601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082F01AtanP3 : Rat := ((16921097349847082975885032561106788745361350668392414722104789849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082F01AtanP4 : Rat := ((43441488601228935175180883220143920162334348577964302147458112155500737286658484535201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082F01AtanP5 : Rat := ((111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082F01AtanP6 : Rat := ((286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082F01AtanH6_exact : hsum (-q11EdgeS002G022082F01AtanDown ^ 2) 6 0 = q11EdgeS002G022082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge8 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (-2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082F01AtanH5_exact : hsum (-q11EdgeS002G022082F01AtanDown ^ 2) 5 1 = q11EdgeS002G022082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge8 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (-2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2567297362757712557449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH6)) = q11EdgeS002G022082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F01AtanDown ^ 2) 5 0 q11EdgeS002G022082F01AtanH6 q11EdgeS002G022082F01AtanH5 q11EdgeS002G022082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_332523459d17d090 : q11EdgeS002G022082F01AtanH4 = N3.frac (13275078339496101508750895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanH4_exact : hsum (-q11EdgeS002G022082F01AtanDown ^ 2) 4 2 = q11EdgeS002G022082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge8 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (-2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F01AtanH4 = N3.frac (13275078339496101508750895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_332523459d17d090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2567297362757712557449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2567297362757712557449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH5) = N3.frac (-2567297362757712557449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2567297362757712557449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275078339496101508750895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH5)) = N3.frac (13275078339496101508750895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275078339496101508750895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275078339496101508750895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH5)) = q11EdgeS002G022082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F01AtanDown ^ 2) 4 1 q11EdgeS002G022082F01AtanH5 q11EdgeS002G022082F01AtanH4 q11EdgeS002G022082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0728992126c348d : q11EdgeS002G022082F01AtanH3 = N3.frac (144450094580479656274563207782990419379209898086639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanH3_exact : hsum (-q11EdgeS002G022082F01AtanDown ^ 2) 3 3 = q11EdgeS002G022082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge8 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (-2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F01AtanH3 = N3.frac (144450094580479656274563207782990419379209898086639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0728992126c348d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F01AtanH4 = N3.frac (13275078339496101508750895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_332523459d17d090
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2567297362757712557449 : Int) * (13275078339496101508750895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-34081073611390375371655807988799938103917666855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH4) = N3.frac (-34081073611390375371655807988799938103917666855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-34081073611390375371655807988799938103917666855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144450094580479656274563207782990419379209898086639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH4)) = N3.frac (144450094580479656274563207782990419379209898086639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144450094580479656274563207782990419379209898086639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144450094580479656274563207782990419379209898086639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH4)) = q11EdgeS002G022082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F01AtanDown ^ 2) 3 2 q11EdgeS002G022082F01AtanH4 q11EdgeS002G022082F01AtanH3 q11EdgeS002G022082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d61b9120c09bd016 : q11EdgeS002G022082F01AtanH2 = N3.frac (1222570784157087502557041777784080306868255490029448921303440498053451385213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanH2_exact : hsum (-q11EdgeS002G022082F01AtanDown ^ 2) 2 4 = q11EdgeS002G022082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge8 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (-2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F01AtanH2 = N3.frac (1222570784157087502557041777784080306868255490029448921303440498053451385213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d61b9120c09bd016
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F01AtanH3 = N3.frac (144450094580479656274563207782990419379209898086639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0728992126c348d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2567297362757712557449 : Int) * (144450094580479656274563207782990419379209898086639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-370846346866567568836678046152444920038170101071003334966519888466823911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH3) = N3.frac (-370846346866567568836678046152444920038170101071003334966519888466823911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-370846346866567568836678046152444920038170101071003334966519888466823911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222570784157087502557041777784080306868255490029448921303440498053451385213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH3)) = N3.frac (1222570784157087502557041777784080306868255490029448921303440498053451385213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222570784157087502557041777784080306868255490029448921303440498053451385213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222570784157087502557041777784080306868255490029448921303440498053451385213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH3)) = q11EdgeS002G022082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F01AtanDown ^ 2) 2 3 q11EdgeS002G022082F01AtanH3 q11EdgeS002G022082F01AtanH2 q11EdgeS002G022082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_414114e029f56d71 : q11EdgeS002G022082F01AtanH1 = N3.frac (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanH1_exact : hsum (-q11EdgeS002G022082F01AtanDown ^ 2) 1 5 = q11EdgeS002G022082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge8 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (-2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F01AtanH1 = N3.frac (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_414114e029f56d71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F01AtanH2 = N3.frac (1222570784157087502557041777784080306868255490029448921303440498053451385213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d61b9120c09bd016
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2567297362757712557449 : Int) * (1222570784157087502557041777784080306868255490029448921303440498053451385213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3138702749951119374443957753950632029867735842530164105239416854661536114595259663496933891601637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH2) = N3.frac (-3138702749951119374443957753950632029867735842530164105239416854661536114595259663496933891601637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3138702749951119374443957753950632029867735842530164105239416854661536114595259663496933891601637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH2)) = N3.frac (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH2)) = q11EdgeS002G022082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F01AtanDown ^ 2) 1 4 q11EdgeS002G022082F01AtanH2 q11EdgeS002G022082F01AtanH1 q11EdgeS002G022082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd3022f37cc36c99 : q11EdgeS002G022082F01AtanH0 = N3.frac (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanH0_exact : hsum (-q11EdgeS002G022082F01AtanDown ^ 2) 0 6 = q11EdgeS002G022082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge8 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (-2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F01AtanH0 = N3.frac (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd3022f37cc36c99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F01AtanH1 = N3.frac (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_414114e029f56d71
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2567297362757712557449 : Int) * (2463926323738700025791806112871882060336255987479403785183593640180002247162044575613024276520143643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6325631552963670469650598910548808728489300143631866216205212603399288725390350012901446555663605796050370767902369646707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH1) = N3.frac (-6325631552963670469650598910548808728489300143631866216205212603399288725390350012901446555663605796050370767902369646707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6325631552963670469650598910548808728489300143631866216205212603399288725390350012901446555663605796050370767902369646707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH1)) = N3.frac (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F01AtanDown ^ 2)) * q11EdgeS002G022082F01AtanH1)) = q11EdgeS002G022082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F01AtanDown ^ 2) 0 5 q11EdgeS002G022082F01AtanH1 q11EdgeS002G022082F01AtanH0 q11EdgeS002G022082F01AtanH1_exact hBridge33
theorem q11EdgeS002G022082F01AtanP0_exact : (q11EdgeS002G022082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ccd841dd9479e8ac : q11EdgeS002G022082F01AtanP1 = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanP1_exact : (q11EdgeS002G022082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G022082F01AtanP1 = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccd841dd9479e8ac
  have hBridge2 : q11EdgeS002G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge10 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2567297362757712557449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01AtanP0 * (q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2567297362757712557449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2567297362757712557449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F01AtanP0 * (q11EdgeS002G022082F01AtanDown ^ 2)) = q11EdgeS002G022082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01AtanDown ^ 2) 0 q11EdgeS002G022082F01AtanP0 q11EdgeS002G022082F01AtanP1 q11EdgeS002G022082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5cdf0f661915f3b3 : q11EdgeS002G022082F01AtanP2 = N3.frac (6591015748822705944360310618791904125387601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanP2_exact : (q11EdgeS002G022082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G022082F01AtanP2 = N3.frac (6591015748822705944360310618791904125387601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5cdf0f661915f3b3
  have hBridge2 : q11EdgeS002G022082F01AtanP1 = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccd841dd9479e8ac
  have hBridge3 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge10 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2567297362757712557449 : Int) * (2567297362757712557449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6591015748822705944360310618791904125387601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01AtanP1 * (q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (6591015748822705944360310618791904125387601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6591015748822705944360310618791904125387601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6591015748822705944360310618791904125387601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F01AtanP1 * (q11EdgeS002G022082F01AtanDown ^ 2)) = q11EdgeS002G022082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01AtanDown ^ 2) 1 q11EdgeS002G022082F01AtanP1 q11EdgeS002G022082F01AtanP2 q11EdgeS002G022082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3067402146c316b8 : q11EdgeS002G022082F01AtanP3 = N3.frac (16921097349847082975885032561106788745361350668392414722104789849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanP3_exact : (q11EdgeS002G022082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G022082F01AtanP3 = N3.frac (16921097349847082975885032561106788745361350668392414722104789849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3067402146c316b8
  have hBridge2 : q11EdgeS002G022082F01AtanP2 = N3.frac (6591015748822705944360310618791904125387601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5cdf0f661915f3b3
  have hBridge3 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge10 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6591015748822705944360310618791904125387601 : Int) * (2567297362757712557449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16921097349847082975885032561106788745361350668392414722104789849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01AtanP2 * (q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (16921097349847082975885032561106788745361350668392414722104789849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16921097349847082975885032561106788745361350668392414722104789849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16921097349847082975885032561106788745361350668392414722104789849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F01AtanP2 * (q11EdgeS002G022082F01AtanDown ^ 2)) = q11EdgeS002G022082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01AtanDown ^ 2) 2 q11EdgeS002G022082F01AtanP2 q11EdgeS002G022082F01AtanP3 q11EdgeS002G022082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_65fb9e1d2b468c4c : q11EdgeS002G022082F01AtanP4 = N3.frac (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanP4_exact : (q11EdgeS002G022082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G022082F01AtanP4 = N3.frac (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_65fb9e1d2b468c4c
  have hBridge2 : q11EdgeS002G022082F01AtanP3 = N3.frac (16921097349847082975885032561106788745361350668392414722104789849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3067402146c316b8
  have hBridge3 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge10 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16921097349847082975885032561106788745361350668392414722104789849 : Int) * (2567297362757712557449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01AtanP3 * (q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F01AtanP3 * (q11EdgeS002G022082F01AtanDown ^ 2)) = q11EdgeS002G022082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01AtanDown ^ 2) 3 q11EdgeS002G022082F01AtanP3 q11EdgeS002G022082F01AtanP4 q11EdgeS002G022082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1505208504f40597 : q11EdgeS002G022082F01AtanP5 = N3.frac (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanP5_exact : (q11EdgeS002G022082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G022082F01AtanP5 = N3.frac (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1505208504f40597
  have hBridge2 : q11EdgeS002G022082F01AtanP4 = N3.frac (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_65fb9e1d2b468c4c
  have hBridge3 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge10 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43441488601228935175180883220143920162334348577964302147458112155500737286658484535201 : Int) * (2567297362757712557449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01AtanP4 * (q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F01AtanP4 * (q11EdgeS002G022082F01AtanDown ^ 2)) = q11EdgeS002G022082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01AtanDown ^ 2) 4 q11EdgeS002G022082F01AtanP4 q11EdgeS002G022082F01AtanP5 q11EdgeS002G022082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc2449353252ce93 : q11EdgeS002G022082F01AtanP6 = N3.frac (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanP6_exact : (q11EdgeS002G022082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G022082F01AtanP6 = N3.frac (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc2449353252ce93
  have hBridge2 : q11EdgeS002G022082F01AtanP5 = N3.frac (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1505208504f40597
  have hBridge3 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50668504643 : Int) * (50668504643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2567297362757712557449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F01AtanDown ^ 2) = (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanDown) := pow_two q11EdgeS002G022082F01AtanDown
  have hBridge10 : (q11EdgeS002G022082F01AtanDown ^ 2) = N3.frac (2567297362757712557449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111527219120204276660739647559830893349009445086247038736166914088694225501039302764818396784383765775262249 : Int) * (2567297362757712557449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F01AtanP5 * (q11EdgeS002G022082F01AtanDown ^ 2)) = N3.frac (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F01AtanP5 * (q11EdgeS002G022082F01AtanDown ^ 2)) = q11EdgeS002G022082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F01AtanDown ^ 2) 5 q11EdgeS002G022082F01AtanP5 q11EdgeS002G022082F01AtanP6 q11EdgeS002G022082F01AtanP5_exact hBridge19
def q11EdgeS002G022082F01AtanSeries : QI := ⟨((7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Rat) / (45045 * 2 ^ 520)), ((7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G022082F01AtanShifted : QI := ⟨((7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Rat) / (45045 * 2 ^ 520)), ((7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G022082F01AtanPositive : QI := ⟨((4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G022082F01AtanValue : QI := ⟨((1676476142763 : Rat) / 1099511627776), ((1676476142765 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33fcb934923456ad : q11EdgeS002G022082F01AtanSeries.lo = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07fd397a1730fa67 : q11EdgeS002G022082F01AtanSeries.hi = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanSeries_exact : atser q11EdgeS002G022082F01AtanRatio = q11EdgeS002G022082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082F01AtanRatio q11EdgeS002G022082F01AtanDown q11EdgeS002G022082F01AtanUp q11EdgeS002G022082F01AtanH0 q11EdgeS002G022082F01AtanP6 q11EdgeS002G022082F01AtanSeries
    q11EdgeS002G022082F01AtanDown_exact q11EdgeS002G022082F01AtanUp_exact q11EdgeS002G022082F01AtanH0_exact q11EdgeS002G022082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F01AtanDown = N3.frac (50668504643) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082F01AtanUp = N3.frac (12667126161) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G022082F01AtanH0 = N3.frac (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd3022f37cc36c99
  have hBridge7 : q11EdgeS002G022082F01AtanP6 = N3.frac (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc2449353252ce93
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50668504643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50668504643 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (50668504643 : Int) * (8941170196018174592688109332079887335823941272009627605742029457809944721562964389378819702560013980129354120117667694901133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (453035723590800099462002101543381400322112268571379142282240993043285956736086403380084385985021947338329088975773225305429164836460519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanH0) = N3.frac (453035723590800099462002101543381400322112268571379142282240993043285956736086403380084385985021947338329088975773225305429164836460519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50668504643 : Int) * (286323535523001974796980060365079769745525672124442196194829702629769320398934101067788379979012088679996117706938494868453442801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14507585389047400993298953170986464588416538446512995091682845720290776120652347112204266788708022257835511031255987640557664940791803425043 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanP6) = N3.frac (14507585389047400993298953170986464588416538446512995091682845720290776120652347112204266788708022257835511031255987640557664940791803425043) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14507585389047400993298953170986464588416538446512995091682845720290776120652347112204266788708022257835511031255987640557664940791803425043 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14507585389047400993298953170986464588416538446512995091682845720290776120652347112204266788708022257835511031255987640557664940791803425043 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanP6) / (13 : Rat)) = N3.frac (14507585389047400993298953170986464588416538446512995091682845720290776120652347112204266788708022257835511031255987640557664940791803425043) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((453035723590800099462002101543381400322112268571379142282240993043285956736086403380084385985021947338329088975773225305429164836460519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14507585389047400993298953170986464588416538446512995091682845720290776120652347112204266788708022257835511031255987640557664940791803425043 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanH0) - ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanP6) / (13 : Rat))) = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((453035723590800099462002101543381400322112268571379142282240993043285956736086403380084385985021947338329088975773225305429164836460519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14507585389047400993298953170986464588416538446512995091682845720290776120652347112204266788708022257835511031255987640557664940791803425043 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7119925584937289902404127468454705858402135039655679480098381482102007519604593428992835094589625016855195088516822199040603461330766576323423970037336310823467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanH0) + ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanP6) / (13 : Rat))) = N3.frac (7119925584937289902404127468454705858402135039655679480098381482102007519604593428992835094589625016855195088516822199040603461330766576323423970037336310823467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12667126161 : Int) * 1099511627776 - (50668504643 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082F01AtanUp - q11EdgeS002G022082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7119925584937289902404127468454705858402135039655679480098381482102007519604593428992835094589625016855195088516822199040603461330766576323423970037336310823467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanH0) + ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F01AtanUp - q11EdgeS002G022082F01AtanDown)) = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082F01AtanSeries.lo = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fcb934923456ad
  have hBridge52 : q11EdgeS002G022082F01AtanSeries.hi = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07fd397a1730fa67
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanH0) - ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanP6) / (13 : Rat))) = q11EdgeS002G022082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanH0) + ((q11EdgeS002G022082F01AtanDown * q11EdgeS002G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F01AtanUp - q11EdgeS002G022082F01AtanDown)) = q11EdgeS002G022082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1d57ef42908b1bfc : q11EdgeS002G022082F01AtanShifted.lo = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8430be46b088ade3 : q11EdgeS002G022082F01AtanShifted.hi = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanShifted_exact : atanS q11EdgeS002G022082F01AtanReduced = q11EdgeS002G022082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082F01AtanReduced q11EdgeS002G022082F01AtanRatio q11EdgeS002G022082F01AtanIndex q11EdgeS002G022082F01AtanSeries q11EdgeS002G022082F01AtanShifted
    q11EdgeS002G022082F01AtanIndex_exact q11EdgeS002G022082F01AtanRatio_exact q11EdgeS002G022082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F01AtanSeries.lo = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fcb934923456ad
  have hBridge5 : q11EdgeS002G022082F01AtanSeries.hi = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07fd397a1730fa67
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082F01AtanSeries.lo) = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082F01AtanSeries.hi) = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082F01AtanShifted.lo = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d57ef42908b1bfc
  have hBridge17 : q11EdgeS002G022082F01AtanShifted.hi = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8430be46b088ade3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082F01AtanSeries.lo) = q11EdgeS002G022082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082F01AtanSeries.hi) = q11EdgeS002G022082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b6caaa71ab8877d9 : q11EdgeS002G022082F01AtanPositive.lo = N3.frac (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f6086ab59a3e0a1 : q11EdgeS002G022082F01AtanPositive.hi = N3.frac (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F01AtanPositive_exact : atanP q11EdgeS002G022082F01AtanMagnitude = q11EdgeS002G022082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082F01AtanMagnitude q11EdgeS002G022082F01AtanReduced q11EdgeS002G022082F01AtanShifted q11EdgeS002G022082F01AtanPositive
    q11EdgeS002G022082F01AtanReduced_exact q11EdgeS002G022082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F01AtanMagnitude = N3.frac (19573885050506290474589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (19573885050506290474589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18671866863056290474588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082F01AtanShifted.lo = N3.frac (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d57ef42908b1bfc
  have hBridge24 : q11EdgeS002G022082F01AtanShifted.hi = N3.frac (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8430be46b088ade3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7119925585077909065853111338517289905618168215898125083434725107592458244850918298967971436947944205267690084357716603152967222659092030387897510848958151801387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F01AtanShifted.hi) = N3.frac (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7119925584937289801866560722356216974840389564719479882371770047766951534242472587377756578468859529279626242770227952240512014726772227258805930350138575275477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F01AtanShifted.lo) = N3.frac (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082F01AtanPositive.lo = N3.frac (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6caaa71ab8877d9
  have hBridge46 : q11EdgeS002G022082F01AtanPositive.hi = N3.frac (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f6086ab59a3e0a1
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F01AtanShifted.hi) = q11EdgeS002G022082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F01AtanShifted.lo) = q11EdgeS002G022082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082F01AtanValue_exact : atanI q11EdgeS002G022082F01AtanArgument = q11EdgeS002G022082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082F01AtanArgument q11EdgeS002G022082F01AtanMagnitude q11EdgeS002G022082F01AtanPositive q11EdgeS002G022082F01AtanValue
    q11EdgeS002G022082F01AtanMagnitude_exact q11EdgeS002G022082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F01AtanArgument = N3.frac (19573885050506290474589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (19573885050506290474589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19573885050506290474589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F01AtanPositive.lo = N3.frac (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6caaa71ab8877d9
  have hBridge10 : q11EdgeS002G022082F01AtanPositive.hi = N3.frac (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f6086ab59a3e0a1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676476142763 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 665158067271222859154278136458793618349031865425148790462642877602661924739862263651276875625776772925474053273900689041516904211033826949434370585084442560112748749737951232 rfl
  have hInt13 : (4496472792387848495914082416168376743662151359693845999530843111078991008869416406667504205040085346020836759769774083329964406502531974532091044182081666658412960661517093057 : Int) * 1099511627776 < ((1676476142763 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2283839531382411351540604461413190457882940953855048278382854315915145012441109042843061150550630282251759760456618178930686922211154323652309299920184395839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G022082F01AtanPositive.lo) = N3.frac (1676476142763) 1099511627776 := root129_rdn_cert (1676476142763 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676476142765 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 665160191909100376309522212947666647180244679763575553361742954785969178551331571756006403108265349321071324752409456885072373172645646167874683943778772665878453218101428223 rfl
  have hInt17 : (4496472792390530595537945877522871433933646758309019312571437390226385087906584522815265489681722255852030981058864749185082890785958124687249983169287890471989725583867655999 : Int) * 1099511627776 ≤ (1676476142765 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2283837406744533834385360384924317429051728139516621515483754238731837758629639734738331623068141705856162488978109411087131453249542504433868986561490065734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G022082F01AtanPositive.hi) = N3.frac (1676476142765) 1099511627776 := root129_rup_cert (1676476142765 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082F01AtanValue.lo = N3.frac (1676476142763) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082F01AtanValue.hi = N3.frac (1676476142765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676476142763 : Int) * 1099511627776 = (1676476142763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082F01AtanPositive.lo) = q11EdgeS002G022082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676476142765 : Int) * 1099511627776 = (1676476142765 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082F01AtanPositive.hi) = q11EdgeS002G022082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082F01 : EV := ⟨⟨((919504619215 : Rat) / 549755813888), ((1839009238437 : Rat) / 1099511627776)⟩, ⟨((2989862650791 : Rat) / 2199023255552), ((1494931325397 : Rat) / 1099511627776)⟩, ⟨((1676476142763 : Rat) / 1099511627776), ((1676476142765 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082F01AtU_exact : edge q11EdgeS002G022082F01U q11EdgeS002G022082Y = q11EdgeS002G022082F01 := by
  refine q11Edge082_exact q11EdgeS002G022082F01U q11EdgeS002G022082Y q11EdgeS002G022082F01LogArgument q11EdgeS002G022082F01AtanArgument q11EdgeS002G022082F01LogValue q11EdgeS002G022082F01AtanValue q11EdgeS002G022082F01
    q11EdgeS002G022082F01LogArgument_exact q11EdgeS002G022082F01AtanArgument_exact q11EdgeS002G022082F01LogValue_exact q11EdgeS002G022082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F01U = N3.frac (19573885050506290474589) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (19573885050506290474589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19573885050506290474589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082F01LogValue.lo = N3.frac (2989862650791) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G022082F01LogValue.hi = N3.frac (1494931325397) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2989862650791 : Int) * (2199023255552 : Int) = (2989862650791 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.lo) = N3.frac (2989862650791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1494931325397 : Int) * (1099511627776 : Int) = (1494931325397 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.hi) = N3.frac (1494931325397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082F01AtanValue.lo = N3.frac (1676476142763) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082F01AtanValue.hi = N3.frac (1676476142765) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2989862650791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (790839395239 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.lo) - (1 : Rat)) = N3.frac (790839395239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19573885050506290474589 : Int) * (790839395239 : Int) * (11063353201840088031771869839360000 : Int) = (15479799415820097729689231057081771 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.lo) - (1 : Rat))) = N3.frac (15479799415820097729689231057081771) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1676476142763 : Int) * (8643244688937568774821773312 : Int) = (2362831205622263585819296875 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.lo) = N3.frac (2362831205622263585819296875) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15479799415820097729689231057081771 : Int) * 8643244688937568774821773312 + (2362831205622263585819296875 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (18504223359016595119537931057081771 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.lo)) = N3.frac (18504223359016595119537931057081771) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1494931325397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395419697621 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.hi) - (1 : Rat)) = N3.frac (395419697621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19573885050506290474589 : Int) * (395419697621 : Int) * (5531676600920044015885934919680000 : Int) = (7739899707939409692420374964252769 : Int) * 5031030560458060805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.hi) - (1 : Rat))) = N3.frac (7739899707939409692420374964252769) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1676476142765 : Int) * (8643244688937568774821773312 : Int) = (2362831205625082392655078125 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.hi) = N3.frac (2362831205625082392655078125) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7739899707939409692420374964252769 : Int) * 8643244688937568774821773312 + (2362831205625082392655078125 : Int) * 5531676600920044015885934919680000) * (5531676600920044015885934919680000 : Int) = (9252111679539462423719624964252769 : Int) * 5531676600920044015885934919680000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.hi)) = N3.frac (9252111679539462423719624964252769) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1839009238430 : Int) * 11063353201840088031771869839360000 ≤ (18504223359016595119537931057081771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4976580527343880768722365942071296 rfl
  have hInt80 : (18504223359016595119537931057081771 : Int) * 1099511627776 < ((1839009238430 : Int)+1) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6086772674496207263049503897288703 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.lo))) = N3.frac (1839009238430) 1099511627776 := root129_rdn_cert (1839009238430 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5531676600920044015885934919680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1839009238437 : Int)-1) * 5531676600920044015885934919680000 < (9252111679539462423719624964252769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3564360949958814597232225884831743 rfl
  have hInt84 : (9252111679539462423719624964252769 : Int) * 1099511627776 ≤ (1839009238437 : Int) * 5531676600920044015885934919680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1967315650961229418653709034848256 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.hi))) = N3.frac (1839009238437) 1099511627776 := root129_rup_cert (1839009238437 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082F01.g.lo = N3.frac (919504619215) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1839009238430 : Int) * 549755813888 = (919504619215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.lo))) = q11EdgeS002G022082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082F01.g.hi = N3.frac (1839009238437) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1839009238437 : Int) * 1099511627776 = (1839009238437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F01AtanValue.hi))) = q11EdgeS002G022082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082F01.l.lo = N3.frac (2989862650791) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2989862650791 : Int) * 2199023255552 = (2989862650791 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.lo) = q11EdgeS002G022082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082F01.l.hi = N3.frac (1494931325397) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1494931325397 : Int) * 1099511627776 = (1494931325397 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F01LogValue.hi) = q11EdgeS002G022082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082F01.a.lo = N3.frac (1676476142763) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676476142763 : Int) * 1099511627776 = (1676476142763 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082F01AtanValue.lo = q11EdgeS002G022082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082F01.a.hi = N3.frac (1676476142765) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676476142765 : Int) * 1099511627776 = (1676476142765 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082F01AtanValue.hi = q11EdgeS002G022082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082F01_exact : edge (q11EdgeS002G022082X + frequencyEdge 1) q11EdgeS002G022082Y = q11EdgeS002G022082F01 := by
  rw [q11EdgeS002G022082F01U_exact]
  exact q11EdgeS002G022082F01AtU_exact

end Li2Lean.P0.Q11Data
end
