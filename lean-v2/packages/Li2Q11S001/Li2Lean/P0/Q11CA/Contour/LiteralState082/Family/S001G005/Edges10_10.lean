/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082F01U : Rat := ((19540226115109030796581 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082F01LogArgument : Rat := ((381980232785476017478717005540233087401289561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082F01AtanArgument : Rat := ((19540226115109030796581 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082F01U_exact : q11EdgeS001G005082X + frequencyEdge 1 = q11EdgeS001G005082F01U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 2 + (3 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (19540226115109030796581 : Int) * 5006094321461720845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G005082X + frequencyEdge 1) = N3.frac (19540226115109030796581) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082F01U = N3.frac (19540226115109030796581) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19540226115109030796581 : Int) * 5006094321461720845000 = (19540226115109030796581 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X + frequencyEdge 1) = q11EdgeS001G005082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082F01LogArgument_exact : q11EdgeS001G005082F01U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082F01LogArgument := by
  have hBridge1 : q11EdgeS001G005082F01U = N3.frac (19540226115109030796581) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19540226115109030796581 : Int) * (19540226115109030796581 : Int) * (25060980355371287241296828628707514025000000 : Int) = (381820436629588966062394505540233087401289561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082F01U * q11EdgeS001G005082F01U) = N3.frac (381820436629588966062394505540233087401289561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01U ^ 2) = (q11EdgeS001G005082F01U * q11EdgeS001G005082F01U) := pow_two q11EdgeS001G005082F01U
  have hBridge8 : (q11EdgeS001G005082F01U ^ 2) = N3.frac (381820436629588966062394505540233087401289561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381820436629588966062394505540233087401289561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (381980232785476017478717005540233087401289561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082F01U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (381980232785476017478717005540233087401289561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082F01LogArgument = N3.frac (381980232785476017478717005540233087401289561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381980232785476017478717005540233087401289561 : Int) * 25060980355371287241296828628707514025000000 = (381980232785476017478717005540233087401289561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082F01U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082F01AtanArgument_exact : q11EdgeS001G005082F01U / q11EdgeS001G005082Y = q11EdgeS001G005082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G005082F01U = N3.frac (19540226115109030796581) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19540226115109030796581 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (19540226115109030796581 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082F01U / q11EdgeS001G005082Y) = N3.frac (19540226115109030796581) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082F01AtanArgument = N3.frac (19540226115109030796581) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19540226115109030796581 : Int) * 399745113650000000000 = (19540226115109030796581 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082F01U / q11EdgeS001G005082Y) = q11EdgeS001G005082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082F01LogK : Int := 4
def q11EdgeS001G005082F01LogDown : Rat := ((130928047049 : Rat) / 137438953472)
def q11EdgeS001G005082F01LogUp : Rat := ((1047424376393 : Rat) / 1099511627776)
def q11EdgeS001G005082F01LogY : Rat := ((-6510906423 : Rat) / 268367000521)
theorem q11EdgeS001G005082F01LogK_exact : logRed q11EdgeS001G005082F01LogArgument = q11EdgeS001G005082F01LogK := by
  have hBridge1 : q11EdgeS001G005082F01LogArgument = N3.frac (381980232785476017478717005540233087401289561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3532912103970841178321738861716851151248041 : Int) * 381980232785476017478717005540233087401289561 + (-53848754867092445331354658786878989678433279 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082F01LogArgument.num = (381980232785476017478717005540233087401289561 : Int) ∧ q11EdgeS001G005082F01LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (3532912103970841178321738861716851151248041) (-53848754867092445331354658786878989678433279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381980232785476017478717005540233087401289561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381980232785476017478717005540233087401289561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381980232785476017478717005540233087401289561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400975685685940595860749258059320224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381980232785476017478717005540233087401289561 : Int) * 1 * (400975685685940595860749258059320224400000000 : Int) = (381980232785476017478717005540233087401289561 : Int) * 25060980355371287241296828628707514025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082F01LogArgument / pow2z (4 : Int)) = N3.frac (381980232785476017478717005540233087401289561) (400975685685940595860749258059320224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400975685685940595860749258059320224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400975685685940595860749258059320224399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381980232785476017478717005540233087401289561 : Int) * 3 ≤ (4 : Int) * 400975685685940595860749258059320224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457962044387334331006846015616581635396131317 rfl
  have hBridge42 : (q11EdgeS001G005082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400975685685940595860749258059320224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400975685685940595860749258059320224399999999 rfl
  have hInt45 : (2 : Int) * 400975685685940595860749258059320224400000000 ≤ (381980232785476017478717005540233087401289561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343989326984546860714652500502058813403868683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G005082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381980232785476017478717005540233087401289561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G005082F01LogDown_exact : rdn (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK) = q11EdgeS001G005082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogArgument = N3.frac (381980232785476017478717005540233087401289561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400975685685940595860749258059320224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381980232785476017478717005540233087401289561 : Int) * 1 * (400975685685940595860749258059320224400000000 : Int) = (381980232785476017478717005540233087401289561 : Int) * 25060980355371287241296828628707514025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK) = N3.frac (381980232785476017478717005540233087401289561) (400975685685940595860749258059320224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400975685685940595860749258059320224400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047424376392 : Int) * 400975685685940595860749258059320224400000000 ≤ (381980232785476017478717005540233087401289561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263209207631774104933926001442460571826446336 rfl
  have hInt18 : (381980232785476017478717005540233087401289561 : Int) * 1099511627776 < ((1047424376392 : Int)+1) * 400975685685940595860749258059320224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137766478054166490926823256616859652573553663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK)) = N3.frac (1047424376392) 1099511627776 := root129_rdn_cert (1047424376392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F01LogDown = N3.frac (130928047049) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047424376392 : Int) * 137438953472 = (130928047049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK)) = q11EdgeS001G005082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F01LogUp_exact : rup (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK) = q11EdgeS001G005082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogArgument = N3.frac (381980232785476017478717005540233087401289561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400975685685940595860749258059320224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381980232785476017478717005540233087401289561 : Int) * 1 * (400975685685940595860749258059320224400000000 : Int) = (381980232785476017478717005540233087401289561 : Int) * 25060980355371287241296828628707514025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK) = N3.frac (381980232785476017478717005540233087401289561) (400975685685940595860749258059320224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400975685685940595860749258059320224400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047424376393 : Int)-1) * 400975685685940595860749258059320224400000000 < (381980232785476017478717005540233087401289561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263209207631774104933926001442460571826446335 rfl
  have hInt18 : (381980232785476017478717005540233087401289561 : Int) * 1099511627776 ≤ (1047424376393 : Int) * 400975685685940595860749258059320224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137766478054166490926823256616859652573553664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK)) = N3.frac (1047424376393) 1099511627776 := root129_rup_cert (1047424376393 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F01LogUp = N3.frac (1047424376393) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047424376393 : Int) * 1099511627776 = (1047424376393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082F01LogArgument / pow2z q11EdgeS001G005082F01LogK)) = q11EdgeS001G005082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F01LogY_exact : logCoordinate q11EdgeS001G005082F01LogDown = q11EdgeS001G005082F01LogY := by
  have hBridge1 : q11EdgeS001G005082F01LogDown = N3.frac (130928047049) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((130928047049 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-6510906423 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082F01LogDown - (1 : Rat)) = N3.frac (-6510906423) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((130928047049 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (268367000521 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082F01LogDown + (1 : Rat)) = N3.frac (268367000521) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6510906423 : Int) * 137438953472 * (268367000521 : Int) = (-6510906423 : Int) * 137438953472 * (268367000521 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082F01LogDown - (1 : Rat)) / (q11EdgeS001G005082F01LogDown + (1 : Rat))) = N3.frac (-6510906423) (268367000521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082F01LogDown = ((q11EdgeS001G005082F01LogDown - (1 : Rat)) / (q11EdgeS001G005082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082F01LogDown = N3.frac (-6510906423) (268367000521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt23 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6510906423 : Int) * 268367000521 = (-6510906423 : Int) * 268367000521 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082F01LogDown = q11EdgeS001G005082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082F01LogH0 : Rat := ((106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716 : Rat) / 106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055)
def q11EdgeS001G005082F01LogH1 : Rat := ((1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127 : Rat) / 4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565)
def q11EdgeS001G005082F01LogH2 : Rat := ((4111023839424113731998538383489365286520651404001046000534207655978656 : Rat) / 20546476826594539415541686808293168555390688905753883449793427410051655)
def q11EdgeS001G005082F01LogH3 : Rat := ((57083159931212171037633084348672347603966220695 : Rat) / 399399184652162546090907862075709176797772669037)
def q11EdgeS001G005082F01LogH4 : Rat := ((792610843777064120880212 : Rat) / 7130063849895203012872659)
def q11EdgeS001G005082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F01LogP1 : Rat := ((42391902449062654929 : Rat) / 72020846968638414271441)
def q11EdgeS001G005082F01LogP2 : Rat := ((1797073393250844320877237967882127995041 : Rat) / 5187002398080033066115686520463755542828216481)
def q11EdgeS001G005082F01LogP3 : Rat := ((76181359980495802943375446769132781658903786765307206207089 : Rat) / 373572305938082534828030669241693973734376161922797880905335043819121)
def q11EdgeS001G005082F01LogP4 : Rat := ((3229472780730103758730200416137084284049929014658011462025255642929054520591681 : Rat) / 26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361)
def q11EdgeS001G005082F01LogP5 : Rat := ((136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649 : Rat) / 1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201)
def q11EdgeS001G005082F01LogP6 : Rat := ((5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921 : Rat) / 139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641)
theorem q11EdgeS001G005082F01LogH6_exact : hsum (q11EdgeS001G005082F01LogY ^ 2) 6 0 = q11EdgeS001G005082F01LogH6 := by
  have hBridge1 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt2 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge6 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge8 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082F01LogH5_exact : hsum (q11EdgeS001G005082F01LogY ^ 2) 5 1 = q11EdgeS001G005082F01LogH5 := by
  have hBridge1 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt2 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge6 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge8 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42391902449062654929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72020846968638414271441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH6)) = q11EdgeS001G005082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 5 0 q11EdgeS001G005082F01LogH6 q11EdgeS001G005082F01LogH5 q11EdgeS001G005082F01LogH6_exact hBridge32
theorem q11EdgeS001G005082F01LogH4_exact : hsum (q11EdgeS001G005082F01LogY ^ 2) 4 2 = q11EdgeS001G005082F01LogH4 := by
  have hBridge1 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt2 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge6 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge8 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogH4 = N3.frac (792610843777064120880212) (7130063849895203012872659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (792229316655022556985851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42391902449062654929 : Int) * (1 : Int) * (792229316655022556985851 : Int) = (42391902449062654929 : Int) * 72020846968638414271441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH5) = N3.frac (42391902449062654929) (792229316655022556985851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (792229316655022556985851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7130063849895203012872659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 792229316655022556985851 + (42391902449062654929 : Int) * 9) * (7130063849895203012872659 : Int) = (792610843777064120880212 : Int) * 9 * 792229316655022556985851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH5)) = N3.frac (792610843777064120880212) (7130063849895203012872659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7130063849895203012872659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7130063849895203012872659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (792610843777064120880212 : Int) * 7130063849895203012872659 = (792610843777064120880212 : Int) * 7130063849895203012872659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH5)) = q11EdgeS001G005082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 4 1 q11EdgeS001G005082F01LogH5 q11EdgeS001G005082F01LogH4 q11EdgeS001G005082F01LogH5_exact hBridge32
theorem q11EdgeS001G005082F01LogH3_exact : hsum (q11EdgeS001G005082F01LogY ^ 2) 3 3 = q11EdgeS001G005082F01LogH3 := by
  have hBridge1 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt2 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge6 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge8 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogH3 = N3.frac (57083159931212171037633084348672347603966220695) (399399184652162546090907862075709176797772669037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F01LogH4 = N3.frac (792610843777064120880212) (7130063849895203012872659) := rfl
  have hInt19 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7130063849895203012872659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57057026378880363727272551725101310971110381291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42391902449062654929 : Int) * (792610843777064120880212 : Int) * (57057026378880363727272551725101310971110381291 : Int) = (3733364618829615765790374795862376122262772 : Int) * 72020846968638414271441 * 7130063849895203012872659 := rfl
  have hBridge23 : ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH4) = N3.frac (3733364618829615765790374795862376122262772) (57057026378880363727272551725101310971110381291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57057026378880363727272551725101310971110381291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (399399184652162546090907862075709176797772669037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57057026378880363727272551725101310971110381291 + (3733364618829615765790374795862376122262772 : Int) * 7) * (399399184652162546090907862075709176797772669037 : Int) = (57083159931212171037633084348672347603966220695 : Int) * 7 * 57057026378880363727272551725101310971110381291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH4)) = N3.frac (57083159931212171037633084348672347603966220695) (399399184652162546090907862075709176797772669037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399399184652162546090907862075709176797772669037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (399399184652162546090907862075709176797772669037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57083159931212171037633084348672347603966220695 : Int) * 399399184652162546090907862075709176797772669037 = (57083159931212171037633084348672347603966220695 : Int) * 399399184652162546090907862075709176797772669037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH4)) = q11EdgeS001G005082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 3 2 q11EdgeS001G005082F01LogH4 q11EdgeS001G005082F01LogH3 q11EdgeS001G005082F01LogH4_exact hBridge32
theorem q11EdgeS001G005082F01LogH2_exact : hsum (q11EdgeS001G005082F01LogY ^ 2) 2 4 = q11EdgeS001G005082F01LogH2 := by
  have hBridge1 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt2 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge6 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge8 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogH2 = N3.frac (4111023839424113731998538383489365286520651404001046000534207655978656) (20546476826594539415541686808293168555390688905753883449793427410051655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F01LogH3 = N3.frac (57083159931212171037633084348672347603966220695) (399399184652162546090907862075709176797772669037) := rfl
  have hInt19 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (399399184652162546090907862075709176797772669037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4109295365318907883108337361658633711078137781150776689958685482010331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42391902449062654929 : Int) * (57083159931212171037633084348672347603966220695 : Int) * (4109295365318907883108337361658633711078137781150776689958685482010331 : Int) = (345694821041169778040204366146315088502724570053862115104434793665 : Int) * 72020846968638414271441 * 399399184652162546090907862075709176797772669037 := rfl
  have hBridge23 : ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH3) = N3.frac (345694821041169778040204366146315088502724570053862115104434793665) (4109295365318907883108337361658633711078137781150776689958685482010331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4109295365318907883108337361658633711078137781150776689958685482010331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20546476826594539415541686808293168555390688905753883449793427410051655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4109295365318907883108337361658633711078137781150776689958685482010331 + (345694821041169778040204366146315088502724570053862115104434793665 : Int) * 5) * (20546476826594539415541686808293168555390688905753883449793427410051655 : Int) = (4111023839424113731998538383489365286520651404001046000534207655978656 : Int) * 5 * 4109295365318907883108337361658633711078137781150776689958685482010331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH3)) = N3.frac (4111023839424113731998538383489365286520651404001046000534207655978656) (20546476826594539415541686808293168555390688905753883449793427410051655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20546476826594539415541686808293168555390688905753883449793427410051655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20546476826594539415541686808293168555390688905753883449793427410051655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4111023839424113731998538383489365286520651404001046000534207655978656 : Int) * 20546476826594539415541686808293168555390688905753883449793427410051655 = (4111023839424113731998538383489365286520651404001046000534207655978656 : Int) * 20546476826594539415541686808293168555390688905753883449793427410051655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH3)) = q11EdgeS001G005082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 2 3 q11EdgeS001G005082F01LogH3 q11EdgeS001G005082F01LogH2 q11EdgeS001G005082F01LogH3_exact hBridge32
theorem q11EdgeS001G005082F01LogH1_exact : hsum (q11EdgeS001G005082F01LogY ^ 2) 1 5 = q11EdgeS001G005082F01LogH1 := by
  have hBridge1 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt2 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge6 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge8 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogH1 = N3.frac (1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127) (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F01LogH2 = N3.frac (4111023839424113731998538383489365286520651404001046000534207655978656) (20546476826594539415541686808293168555390688905753883449793427410051655) := rfl
  have hInt19 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20546476826594539415541686808293168555390688905753883449793427410051655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1479774663272840759865101729018748649743703120973422971720162293727003128392070486887001284855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42391902449062654929 : Int) * (4111023839424113731998538383489365286520651404001046000534207655978656 : Int) * (1479774663272840759865101729018748649743703120973422971720162293727003128392070486887001284855 : Int) = (174274121566638045571939794210229618905631689896629246419359168692845341520885143117195424 : Int) * 72020846968638414271441 * 20546476826594539415541686808293168555390688905753883449793427410051655 := rfl
  have hBridge23 : ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH2) = N3.frac (174274121566638045571939794210229618905631689896629246419359168692845341520885143117195424) (1479774663272840759865101729018748649743703120973422971720162293727003128392070486887001284855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1479774663272840759865101729018748649743703120973422971720162293727003128392070486887001284855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1479774663272840759865101729018748649743703120973422971720162293727003128392070486887001284855 + (174274121566638045571939794210229618905631689896629246419359168692845341520885143117195424 : Int) * 3) * (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 : Int) = (1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127 : Int) * 3 * 1479774663272840759865101729018748649743703120973422971720162293727003128392070486887001284855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH2)) = N3.frac (1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127) (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127 : Int) * 4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 = (1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127 : Int) * 4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH2)) = q11EdgeS001G005082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 1 4 q11EdgeS001G005082F01LogH2 q11EdgeS001G005082F01LogH1 q11EdgeS001G005082F01LogH2_exact hBridge32
theorem q11EdgeS001G005082F01LogH0_exact : hsum (q11EdgeS001G005082F01LogY ^ 2) 0 6 = q11EdgeS001G005082F01LogH0 := by
  have hBridge1 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt2 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge6 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge8 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F01LogH0 = N3.frac (106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716) (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F01LogH1 = N3.frac (1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127) (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565) := rfl
  have hInt19 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42391902449062654929 : Int) * (1480297485637540674001817548401379338600420016043112859459420371233081664416633142316352871127 : Int) * (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) = (20917542202246450252805419530397268281119729332162910530658851782848193573780409678743463595409243558234136111661 : Int) * 72020846968638414271441 * 4439323989818522279595305187056245949231109362920268915160486881181009385176211460661003854565 := rfl
  have hBridge23 : ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH1) = N3.frac (20917542202246450252805419530397268281119729332162910530658851782848193573780409678743463595409243558234136111661) (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 + (20917542202246450252805419530397268281119729332162910530658851782848193573780409678743463595409243558234136111661 : Int) * 1) * (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) = (106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716 : Int) * 1 * 106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH1)) = N3.frac (106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716) (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716 : Int) * 106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 = (106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716 : Int) * 106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F01LogY ^ 2) * q11EdgeS001G005082F01LogH1)) = q11EdgeS001G005082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 0 5 q11EdgeS001G005082F01LogH1 q11EdgeS001G005082F01LogH0 q11EdgeS001G005082F01LogH1_exact hBridge32
theorem q11EdgeS001G005082F01LogP0_exact : (q11EdgeS001G005082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F01LogP0 := by
  have hBridge1 : q11EdgeS001G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082F01LogP1_exact : (q11EdgeS001G005082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F01LogP1 := by
  have hBridge1 : q11EdgeS001G005082F01LogP1 = N3.frac (42391902449062654929) (72020846968638414271441) := rfl
  have hBridge2 : q11EdgeS001G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt4 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge8 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge10 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42391902449062654929 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 1 * 72020846968638414271441 := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogP0 * (q11EdgeS001G005082F01LogY ^ 2)) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42391902449062654929 : Int) * 72020846968638414271441 = (42391902449062654929 : Int) * 72020846968638414271441 := rfl
  have hBridge19 : (q11EdgeS001G005082F01LogP0 * (q11EdgeS001G005082F01LogY ^ 2)) = q11EdgeS001G005082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 0 q11EdgeS001G005082F01LogP0 q11EdgeS001G005082F01LogP1 q11EdgeS001G005082F01LogP0_exact hBridge19
theorem q11EdgeS001G005082F01LogP2_exact : (q11EdgeS001G005082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F01LogP2 := by
  have hBridge1 : q11EdgeS001G005082F01LogP2 = N3.frac (1797073393250844320877237967882127995041) (5187002398080033066115686520463755542828216481) := rfl
  have hBridge2 : q11EdgeS001G005082F01LogP1 = N3.frac (42391902449062654929) (72020846968638414271441) := rfl
  have hBridge3 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt4 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge8 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge10 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge9.trans hBridge8
  have hInt11 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5187002398080033066115686520463755542828216481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42391902449062654929 : Int) * (42391902449062654929 : Int) * (5187002398080033066115686520463755542828216481 : Int) = (1797073393250844320877237967882127995041 : Int) * 72020846968638414271441 * 72020846968638414271441 := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogP1 * (q11EdgeS001G005082F01LogY ^ 2)) = N3.frac (1797073393250844320877237967882127995041) (5187002398080033066115686520463755542828216481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5187002398080033066115686520463755542828216481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5187002398080033066115686520463755542828216481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1797073393250844320877237967882127995041 : Int) * 5187002398080033066115686520463755542828216481 = (1797073393250844320877237967882127995041 : Int) * 5187002398080033066115686520463755542828216481 := rfl
  have hBridge19 : (q11EdgeS001G005082F01LogP1 * (q11EdgeS001G005082F01LogY ^ 2)) = q11EdgeS001G005082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 1 q11EdgeS001G005082F01LogP1 q11EdgeS001G005082F01LogP2 q11EdgeS001G005082F01LogP1_exact hBridge19
theorem q11EdgeS001G005082F01LogP3_exact : (q11EdgeS001G005082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F01LogP3 := by
  have hBridge1 : q11EdgeS001G005082F01LogP3 = N3.frac (76181359980495802943375446769132781658903786765307206207089) (373572305938082534828030669241693973734376161922797880905335043819121) := rfl
  have hBridge2 : q11EdgeS001G005082F01LogP2 = N3.frac (1797073393250844320877237967882127995041) (5187002398080033066115686520463755542828216481) := rfl
  have hBridge3 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt4 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge8 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge10 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge9.trans hBridge8
  have hInt11 : (5187002398080033066115686520463755542828216481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373572305938082534828030669241693973734376161922797880905335043819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1797073393250844320877237967882127995041 : Int) * (42391902449062654929 : Int) * (373572305938082534828030669241693973734376161922797880905335043819121 : Int) = (76181359980495802943375446769132781658903786765307206207089 : Int) * 5187002398080033066115686520463755542828216481 * 72020846968638414271441 := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogP2 * (q11EdgeS001G005082F01LogY ^ 2)) = N3.frac (76181359980495802943375446769132781658903786765307206207089) (373572305938082534828030669241693973734376161922797880905335043819121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373572305938082534828030669241693973734376161922797880905335043819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373572305938082534828030669241693973734376161922797880905335043819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76181359980495802943375446769132781658903786765307206207089 : Int) * 373572305938082534828030669241693973734376161922797880905335043819121 = (76181359980495802943375446769132781658903786765307206207089 : Int) * 373572305938082534828030669241693973734376161922797880905335043819121 := rfl
  have hBridge19 : (q11EdgeS001G005082F01LogP2 * (q11EdgeS001G005082F01LogY ^ 2)) = q11EdgeS001G005082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 2 q11EdgeS001G005082F01LogP2 q11EdgeS001G005082F01LogP3 q11EdgeS001G005082F01LogP2_exact hBridge19
theorem q11EdgeS001G005082F01LogP4_exact : (q11EdgeS001G005082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F01LogP4 := by
  have hBridge1 : q11EdgeS001G005082F01LogP4 = N3.frac (3229472780730103758730200416137084284049929014658011462025255642929054520591681) (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361) := rfl
  have hBridge2 : q11EdgeS001G005082F01LogP3 = N3.frac (76181359980495802943375446769132781658903786765307206207089) (373572305938082534828030669241693973734376161922797880905335043819121) := rfl
  have hBridge3 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt4 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge8 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge10 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge9.trans hBridge8
  have hInt11 : (373572305938082534828030669241693973734376161922797880905335043819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76181359980495802943375446769132781658903786765307206207089 : Int) * (42391902449062654929 : Int) * (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 : Int) = (3229472780730103758730200416137084284049929014658011462025255642929054520591681 : Int) * 373572305938082534828030669241693973734376161922797880905335043819121 * 72020846968638414271441 := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogP3 * (q11EdgeS001G005082F01LogY ^ 2)) = N3.frac (3229472780730103758730200416137084284049929014658011462025255642929054520591681) (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3229472780730103758730200416137084284049929014658011462025255642929054520591681 : Int) * 26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 = (3229472780730103758730200416137084284049929014658011462025255642929054520591681 : Int) * 26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 := rfl
  have hBridge19 : (q11EdgeS001G005082F01LogP3 * (q11EdgeS001G005082F01LogY ^ 2)) = q11EdgeS001G005082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 3 q11EdgeS001G005082F01LogP3 q11EdgeS001G005082F01LogP4 q11EdgeS001G005082F01LogP3_exact hBridge19
theorem q11EdgeS001G005082F01LogP5_exact : (q11EdgeS001G005082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F01LogP5 := by
  have hBridge1 : q11EdgeS001G005082F01LogP5 = N3.frac (136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649) (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201) := rfl
  have hBridge2 : q11EdgeS001G005082F01LogP4 = N3.frac (3229472780730103758730200416137084284049929014658011462025255642929054520591681) (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361) := rfl
  have hBridge3 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt4 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge8 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge10 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge9.trans hBridge8
  have hInt11 : (26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3229472780730103758730200416137084284049929014658011462025255642929054520591681 : Int) * (42391902449062654929 : Int) * (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 : Int) = (136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649 : Int) * 26904993877688013815729122345795429995340056744971326758548405340490965970764917943400023361 * 72020846968638414271441 := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogP4 * (q11EdgeS001G005082F01LogY ^ 2)) = N3.frac (136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649) (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649 : Int) * 1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 = (136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649 : Int) * 1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 := rfl
  have hBridge19 : (q11EdgeS001G005082F01LogP4 * (q11EdgeS001G005082F01LogY ^ 2)) = q11EdgeS001G005082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 4 q11EdgeS001G005082F01LogP4 q11EdgeS001G005082F01LogP5 q11EdgeS001G005082F01LogP4_exact hBridge19
theorem q11EdgeS001G005082F01LogP6_exact : (q11EdgeS001G005082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F01LogP6 := by
  have hBridge1 : q11EdgeS001G005082F01LogP6 = N3.frac (5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921) (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641) := rfl
  have hBridge2 : q11EdgeS001G005082F01LogP5 = N3.frac (136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649) (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201) := rfl
  have hBridge3 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hInt4 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge8 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge10 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge9.trans hBridge8
  have hInt11 : (1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136903495082613667925522965370268356217964436904841277129366942856769634453239571975951569811045649 : Int) * (42391902449062654929 : Int) * (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 : Int) = (5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921 : Int) * 1937720446757121884735045630613148891996740522260118468377222654360927622481137610682158576484523893436435195133201 * 72020846968638414271441 := rfl
  have hBridge15 : (q11EdgeS001G005082F01LogP5 * (q11EdgeS001G005082F01LogY ^ 2)) = N3.frac (5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921) (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921 : Int) * 139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 = (5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921 : Int) * 139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 := rfl
  have hBridge19 : (q11EdgeS001G005082F01LogP5 * (q11EdgeS001G005082F01LogY ^ 2)) = q11EdgeS001G005082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01LogY ^ 2) 5 q11EdgeS001G005082F01LogP5 q11EdgeS001G005082F01LogP6 q11EdgeS001G005082F01LogP5_exact hBridge19
def q11EdgeS001G005082F01LogPositive : QI := ⟨((1497566058545 : Rat) / 549755813888), ((748783029273 : Rat) / 274877906944)⟩
theorem q11EdgeS001G005082F01LogPositive_exact : logPos q11EdgeS001G005082F01LogArgument q11EdgeS001G005082F01LogK = q11EdgeS001G005082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082F01LogArgument q11EdgeS001G005082F01LogK q11EdgeS001G005082F01LogDown q11EdgeS001G005082F01LogUp q11EdgeS001G005082F01LogY q11EdgeS001G005082F01LogH0 q11EdgeS001G005082F01LogP6 q11EdgeS001G005082F01LogPositive
    q11EdgeS001G005082F01LogDown_exact q11EdgeS001G005082F01LogUp_exact q11EdgeS001G005082F01LogY_exact q11EdgeS001G005082F01LogH0_exact q11EdgeS001G005082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F01LogDown = N3.frac (130928047049) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G005082F01LogUp = N3.frac (1047424376393) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082F01LogY = N3.frac (-6510906423) (268367000521) := rfl
  have hBridge7 : q11EdgeS001G005082F01LogH0 = N3.frac (106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716) (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055) := rfl
  have hBridge8 : q11EdgeS001G005082F01LogP6 = N3.frac (5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921) (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (130928047049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130928047048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (268367000521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268367000520 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6510906423 : Int) * 1 < (0 : Int) * 268367000521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6510906422 rfl
  have hBridge16 : q11EdgeS001G005082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082F01LogY) = N3.frac (6510906423) (268367000521) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6510906423) (268367000521))
  have hInt18 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6510906423 : Int) * (106595542113843950110680315103253586328101848453638678671277904841633867430036348997197465170244223382562169868437716 : Int) * (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 : Int) = (-694033599812193571995320024505437683421423310494968690682056416251376745264554167809322584976261902500170817993228190079849868 : Int) * 268367000521 * 106574624571641703660427509683723189059820728724306515760747245989851019236462568587518721706648814139003935732326055 := rfl
  have hBridge22 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0) = N3.frac (-694033599812193571995320024505437683421423310494968690682056416251376745264554167809322584976261902500170817993228190079849868) (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-694033599812193571995320024505437683421423310494968690682056416251376745264554167809322584976261902500170817993228190079849868 : Int) * (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 : Int) = (-1388067199624387143990640049010875366842846620989937381364112832502753490529108335618645169952523805000341635986456380159699736 : Int) * 1 * 28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) = N3.frac (-1388067199624387143990640049010875366842846620989937381364112832502753490529108335618645169952523805000341635986456380159699736) (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37452296983702383377311852422012393529806476193034051906936982164133793471554032895918635901901986455048998990174352105750502687630301178402522785961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6510906423 : Int) * (5803599608477887485417102753783924540426674613191030186215496004684345532626759345847076800580404150407844009553853921 : Int) * (37452296983702383377311852422012393529806476193034051906936982164133793471554032895918635901901986455048998990174352105750502687630301178402522785961 : Int) = (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583 : Int) * 268367000521 * 139556267763896335511899233588007813294683792964499345196811915461270519535680960095052132685389132516148635820577466093929741185365212641 := rfl
  have hBridge32 : ((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) = N3.frac (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583) (37452296983702383377311852422012393529806476193034051906936982164133793471554032895918635901901986455048998990174352105750502687630301178402522785961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (268367000521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6510906423 : Int) * (-6510906423 : Int) * (72020846968638414271441 : Int) = (42391902449062654929 : Int) * 268367000521 * 268367000521 := rfl
  have hBridge37 : (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) = N3.frac (42391902449062654929) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082F01LogY ^ 2) = (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogY) := pow_two q11EdgeS001G005082F01LogY
  have hBridge39 : (q11EdgeS001G005082F01LogY ^ 2) = N3.frac (42391902449062654929) (72020846968638414271441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 72020846968638414271441 - (42391902449062654929 : Int) * 1) * (72020846968638414271441 : Int) = (71978455066189351616512 : Int) * 1 * 72020846968638414271441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2)) = N3.frac (71978455066189351616512) (72020846968638414271441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (37452296983702383377311852422012393529806476193034051906936982164133793471554032895918635901901986455048998990174352105750502687630301178402522785961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72020846968638414271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37430252337088913390981195538623700756637402808954196487585017893751609810469666977169934424776198417565558623089527642823098369617694244198942769152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71978455066189351616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583 : Int) * 72020846968638414271441 * (37430252337088913390981195538623700756637402808954196487585017893751609810469666977169934424776198417565558623089527642823098369617694244198942769152 : Int) = (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583 : Int) * 37452296983702383377311852422012393529806476193034051906936982164133793471554032895918635901901986455048998990174352105750502687630301178402522785961 * (71978455066189351616512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))) = N3.frac (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583) (37430252337088913390981195538623700756637402808954196487585017893751609810469666977169934424776198417565558623089527642823098369617694244198942769152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37430252337088913390981195538623700756637402808954196487585017893751609810469666977169934424776198417565558623089527642823098369617694244198942769152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583 : Int) * (18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 : Int) = (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583 : Int) * 1 * 37430252337088913390981195538623700756637402808954196487585017893751609810469666977169934424776198417565558623089527642823098369617694244198942769152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2)))) = N3.frac (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583) (18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G005082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G005082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G005082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047424376393 : Int) * 137438953472 - (130928047049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G005082F01LogUp - q11EdgeS001G005082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047424376392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (130928047049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1047424376392 : Int) = (1 : Int) * 1099511627776 * (130928047049 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082F01LogUp - q11EdgeS001G005082F01LogDown) / q11EdgeS001G005082F01LogDown) = N3.frac (1) (1047424376392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1388067199624387143990640049010875366842846620989937381364112832502753490529108335618645169952523805000341635986456380159699736 : Int) * 18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 - (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583 : Int) * 28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655) * (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) = (-49955466278507617446875527866825377427275963298368447929551936205525797257009574929194375799258716962765449546052555843785573699251183210089414722481 : Int) * 28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 * 18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) = N3.frac (-49955466278507617446875527866825377427275963298368447929551936205525797257009574929194375799258716962765449546052555843785573699251183210089414722481) (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49955466278507617446875527866825377427275963298368447929551936205525797257009574929194375799258716962765449546052555843785573699251183210089414722481 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680) * (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 : Int) = (267406335829023896917999134513363968551927390236640032341595855303212213249657404617698541201063288766593714132512932321831319467975147049731598713482708294780736799 : Int) * 1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) + ((q11EdgeS001G005082F01LogK : Rat) * L2.lo)) = N3.frac (267406335829023896917999134513363968551927390236640032341595855303212213249657404617698541201063288766593714132512932321831319467975147049731598713482708294780736799) (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1388067199624387143990640049010875366842846620989937381364112832502753490529108335618645169952523805000341635986456380159699736 : Int) * 18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 + (37786693967358962882273533153662741844411358899556518965417358999030143415930923486551010716673243510826289631386260858642634583 : Int) * 28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655) * (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) = (-49955466278507617442718991530415891510225874651465546326666686726574580170813665439301060023506315379244838367218499057594681839798694515638724918351 : Int) * 28601112327943148488063277098374473623636691005722566380528150875907663640144131166323635022345476313206101387098196918726874655 * 18715126168544456695490597769311850378318701404477098243792508946875804905234833488584967212388099208782779311544763821411549184808847122099471384576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) = N3.frac (-49955466278507617442718991530415891510225874651465546326666686726574580170813665439301060023506315379244838367218499057594681839798694515638724918351) (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047424376392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49955466278507617442718991530415891510225874651465546326666686726574580170813665439301060023506315379244838367218499057594681839798694515638724918351 : Int) * 1047424376392 + (1 : Int) * 1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680) * (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) = (-49955466277524890706097085532787862538097041539667672723024800554946120177058648082099561174820760587462325967388396190672705902946695342842594655311 : Int) * 1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 * 1047424376392 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) + ((q11EdgeS001G005082F01LogUp - q11EdgeS001G005082F01LogDown) / q11EdgeS001G005082F01LogDown)) = N3.frac (-49955466277524890706097085532787862538097041539667672723024800554946120177058648082099561174820760587462325967388396190672705902946695342842594655311) (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49955466277524890706097085532787862538097041539667672723024800554946120177058648082099561174820760587462325967388396190672705902946695342842594655311 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680) * (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 : Int) = (267406335829117617043664395790669313644909382316179272443386974874856484975653925500820746144108868652342750574829897566033464018760625251402947369929923028558916321 : Int) * 1029331939269945118251982877312151770807528577246240403408587992078169269787915841872173196681345456483052862134962010177635205164486591715470926151680 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) + ((q11EdgeS001G005082F01LogUp - q11EdgeS001G005082F01LogDown) / q11EdgeS001G005082F01LogDown)) + ((q11EdgeS001G005082F01LogK : Rat) * L2.hi)) = N3.frac (267406335829117617043664395790669313644909382316179272443386974874856484975653925500820746144108868652342750574829897566033464018760625251402947369929923028558916321) (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995132117090 : Int) * 98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 ≤ (267406335829023896917999134513363968551927390236640032341595855303212213249657404617698541201063288766593714132512932321831319467975147049731598713482708294780736799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7096523196167153198149932989532571504035530216486724206464153981840168819521517619639561529480133016361416677138552013262424145389003997282915223345162877113729024 rfl
  have hInt115 : (267406335829023896917999134513363968551927390236640032341595855303212213249657404617698541201063288766593714132512932321831319467975147049731598713482708294780736799 : Int) * 1099511627776 < ((2995132117090 : Int)+1) * 98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91068220157671301835341476055892058738076493828145272273389284593729868048375119521795412824438462915936562881325689985184536796353567997066652776654837122886270975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) + ((q11EdgeS001G005082F01LogK : Rat) * L2.lo))) = N3.frac (2995132117090) 1099511627776 := root129_rdn_cert (2995132117090 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995132117092 : Int)-1) * 98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 < (267406335829117617043664395790669313644909382316179272443386974874856484975653925500820746144108868652342750574829897566033464018760625251402947369929923028558916321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11978147767911400070999434114152126491252654558304541086655773682757863866097482536523498317328700799533821711791611439004900105876197034441016181201819621283332095 rfl
  have hInt119 : (267406335829117617043664395790669313644909382316179272443386974874856484975653925500820746144108868652342750574829897566033464018760625251402947369929923028558916321 : Int) * 1099511627776 ≤ (2995132117092 : Int) * 98164743353838455033491409045424630242112024044631996479853438575570036867896637141434974353918595932297979558464241998446960941742571994349568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86186595585927054962491974931272503750859369486327455393197664892812173001799154604911476036589895132764157846672630559442060835866374959908551818798180378716667904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) + ((q11EdgeS001G005082F01LogUp - q11EdgeS001G005082F01LogDown) / q11EdgeS001G005082F01LogDown)) + ((q11EdgeS001G005082F01LogK : Rat) * L2.hi))) = N3.frac (2995132117092) 1099511627776 := root129_rup_cert (2995132117092 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082F01LogPositive.lo = N3.frac (1497566058545) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G005082F01LogPositive.hi = N3.frac (748783029273) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995132117090 : Int) * 549755813888 = (1497566058545 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) + ((q11EdgeS001G005082F01LogK : Rat) * L2.lo))) = q11EdgeS001G005082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995132117092 : Int) * 274877906944 = (748783029273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082F01LogY * q11EdgeS001G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F01LogY) * q11EdgeS001G005082F01LogP6) / ((1 : Rat) - (q11EdgeS001G005082F01LogY ^ 2))))) + ((q11EdgeS001G005082F01LogUp - q11EdgeS001G005082F01LogDown) / q11EdgeS001G005082F01LogDown)) + ((q11EdgeS001G005082F01LogK : Rat) * L2.hi))) = q11EdgeS001G005082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082F01LogValue : QI := ⟨((1497566058545 : Rat) / 549755813888), ((748783029273 : Rat) / 274877906944)⟩
theorem q11EdgeS001G005082F01LogValue_exact : logI q11EdgeS001G005082F01LogArgument = q11EdgeS001G005082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082F01LogArgument q11EdgeS001G005082F01LogK q11EdgeS001G005082F01LogPositive q11EdgeS001G005082F01LogValue q11EdgeS001G005082F01LogK_exact q11EdgeS001G005082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F01LogArgument = N3.frac (381980232785476017478717005540233087401289561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (381980232785476017478717005540233087401289561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381980232785476017478717005540233087401289560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F01LogPositive.lo = N3.frac (1497566058545) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G005082F01LogPositive.hi = N3.frac (748783029273) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G005082F01LogValue.lo = N3.frac (1497566058545) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G005082F01LogValue.hi = N3.frac (748783029273) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497566058545 : Int) * 549755813888 = (1497566058545 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G005082F01LogPositive.lo = q11EdgeS001G005082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748783029273 : Int) * 274877906944 = (748783029273 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G005082F01LogPositive.hi = q11EdgeS001G005082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082F01AtanMagnitude : Rat := ((19540226115109030796581 : Rat) / 399745113650000000000)
def q11EdgeS001G005082F01AtanReduced : Rat := ((399745113650000000000 : Rat) / 19540226115109030796581)
def q11EdgeS001G005082F01AtanRatio : Rat := ((399745113650000000000 : Rat) / 19540226115109030796581)
def q11EdgeS001G005082F01AtanDown : Rat := ((5623327975 : Rat) / 274877906944)
def q11EdgeS001G005082F01AtanUp : Rat := ((22493311901 : Rat) / 1099511627776)
def q11EdgeS001G005082F01AtanIndex : Nat := 0
theorem q11EdgeS001G005082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082F01AtanArgument = q11EdgeS001G005082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082F01AtanArgument = N3.frac (19540226115109030796581) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (19540226115109030796581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540226115109030796581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082F01AtanMagnitude = N3.frac (19540226115109030796581) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19540226115109030796581 : Int) * 399745113650000000000 = (19540226115109030796581 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082F01AtanArgument = q11EdgeS001G005082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082F01AtanMagnitude = q11EdgeS001G005082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G005082F01AtanMagnitude = N3.frac (19540226115109030796581) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (19540226115109030796581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19140481001459030796580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (19540226115109030796581 : Int) = (399745113650000000000 : Int) * 1 * (19540226115109030796581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082F01AtanMagnitude) = N3.frac (399745113650000000000) (19540226115109030796581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082F01AtanReduced = N3.frac (399745113650000000000) (19540226115109030796581) := rfl
  have hInt14 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 19540226115109030796581 = (399745113650000000000 : Int) * 19540226115109030796581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082F01AtanMagnitude) = q11EdgeS001G005082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082F01AtanIndex_exact : atIdx q11EdgeS001G005082F01AtanReduced = q11EdgeS001G005082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G005082F01AtanReduced = N3.frac (399745113650000000000) (19540226115109030796581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19540226115109030796581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19540226115109030796580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 19540226115109030796581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16342265205909030796580 rfl
  have hBridge13 : q11EdgeS001G005082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082F01AtanIndex]
theorem q11EdgeS001G005082F01AtanRatio_exact : (q11EdgeS001G005082F01AtanReduced - (q11EdgeS001G005082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082F01AtanReduced * ((q11EdgeS001G005082F01AtanIndex : Rat) / 4)) = q11EdgeS001G005082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G005082F01AtanReduced = N3.frac (399745113650000000000) (19540226115109030796581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 19540226115109030796581) * (19540226115109030796581 : Int) = (399745113650000000000 : Int) * 19540226115109030796581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082F01AtanReduced - ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (19540226115109030796581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19540226115109030796581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082F01AtanReduced * ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082F01AtanReduced * ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (19540226115109030796581 : Int) = (399745113650000000000 : Int) * 19540226115109030796581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F01AtanReduced - ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F01AtanReduced * ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (19540226115109030796581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082F01AtanRatio = N3.frac (399745113650000000000) (19540226115109030796581) := rfl
  have hInt35 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19540226115109030796581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 19540226115109030796581 = (399745113650000000000 : Int) * 19540226115109030796581 := rfl
  have hBridge38 : ((q11EdgeS001G005082F01AtanReduced - ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F01AtanReduced * ((q11EdgeS001G005082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082F01AtanDown_exact : rdn q11EdgeS001G005082F01AtanRatio = q11EdgeS001G005082F01AtanDown := by
  have hBridge1 : q11EdgeS001G005082F01AtanRatio = N3.frac (399745113650000000000) (19540226115109030796581) := rfl
  have hInt2 : 0 < (19540226115109030796581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22493311900 : Int) * 19540226115109030796581 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140884528198113386100 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((22493311900 : Int)+1) * 19540226115109030796581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18399341586910917410480 rfl
  have hBridge5 : (rdn q11EdgeS001G005082F01AtanRatio) = N3.frac (22493311900) 1099511627776 := root129_rdn_cert (22493311900 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22493311900 : Int) * 274877906944 = (5623327975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082F01AtanRatio) = q11EdgeS001G005082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082F01AtanUp_exact : rup q11EdgeS001G005082F01AtanRatio = q11EdgeS001G005082F01AtanUp := by
  have hBridge1 : q11EdgeS001G005082F01AtanRatio = N3.frac (399745113650000000000) (19540226115109030796581) := rfl
  have hInt2 : 0 < (19540226115109030796581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22493311901 : Int)-1) * 19540226115109030796581 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1140884528198113386099 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (22493311901 : Int) * 19540226115109030796581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18399341586910917410481 rfl
  have hBridge5 : (rup q11EdgeS001G005082F01AtanRatio) = N3.frac (22493311901) 1099511627776 := root129_rup_cert (22493311901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F01AtanUp = N3.frac (22493311901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22493311901 : Int) * 1099511627776 = (22493311901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082F01AtanRatio) = q11EdgeS001G005082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082F01AtanH0 : Rat := ((1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS001G005082F01AtanH1 : Rat := ((7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS001G005082F01AtanH2 : Rat := ((298842556034567548661045919571660350836432202742190871790436864439810133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G005082F01AtanH3 : Rat := ((565006174980392669170978990466879066849139152479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G005082F01AtanH4 : Rat := ((830851904627427799204871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G005082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F01AtanP1 : Rat := ((31621817514417600625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G005082F01AtanP2 : Rat := ((999939342915127721711139082782000390625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G005082F01AtanP3 : Rat := ((31619899427148812900515662555347153546652156508125244140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G005082F01AtanP4 : Rat := ((999878689509537388625049804059254017876974447147556835686932423437652587890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G005082F01AtanP5 : Rat := ((31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G005082F01AtanP6 : Rat := ((999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G005082F01AtanH6_exact : hsum (-q11EdgeS001G005082F01AtanDown ^ 2) 6 0 = q11EdgeS001G005082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge8 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (-31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082F01AtanH5_exact : hsum (-q11EdgeS001G005082F01AtanDown ^ 2) 5 1 = q11EdgeS001G005082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge8 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (-31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-31621817514417600625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH6)) = q11EdgeS001G005082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F01AtanDown ^ 2) 5 0 q11EdgeS001G005082F01AtanH6 q11EdgeS001G005082F01AtanH5 q11EdgeS001G005082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_108c922b19f3f897 : q11EdgeS001G005082F01AtanH4 = N3.frac (830851904627427799204871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanH4_exact : hsum (-q11EdgeS001G005082F01AtanDown ^ 2) 4 2 = q11EdgeS001G005082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge8 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (-31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F01AtanH4 = N3.frac (830851904627427799204871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_108c922b19f3f897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31621817514417600625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-31621817514417600625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH5) = N3.frac (-31621817514417600625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-31621817514417600625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830851904627427799204871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH5)) = N3.frac (830851904627427799204871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830851904627427799204871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830851904627427799204871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH5)) = q11EdgeS001G005082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F01AtanDown ^ 2) 4 1 q11EdgeS001G005082F01AtanH5 q11EdgeS001G005082F01AtanH4 q11EdgeS001G005082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aaf6f99a81be9a1a : q11EdgeS001G005082F01AtanH3 = N3.frac (565006174980392669170978990466879066849139152479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanH3_exact : hsum (-q11EdgeS001G005082F01AtanDown ^ 2) 3 3 = q11EdgeS001G005082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge8 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (-31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F01AtanH3 = N3.frac (565006174980392669170978990466879066849139152479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aaf6f99a81be9a1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F01AtanH4 = N3.frac (830851904627427799204871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_108c922b19f3f897
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-31621817514417600625 : Int) * (830851904627427799204871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-26273047309634818300321919303001022632644375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH4) = N3.frac (-26273047309634818300321919303001022632644375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-26273047309634818300321919303001022632644375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565006174980392669170978990466879066849139152479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH4)) = N3.frac (565006174980392669170978990466879066849139152479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565006174980392669170978990466879066849139152479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565006174980392669170978990466879066849139152479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH4)) = q11EdgeS001G005082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F01AtanDown ^ 2) 3 2 q11EdgeS001G005082F01AtanH4 q11EdgeS001G005082F01AtanH3 q11EdgeS001G005082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5abd0aecb327ec35 : q11EdgeS001G005082F01AtanH2 = N3.frac (298842556034567548661045919571660350836432202742190871790436864439810133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanH2_exact : hsum (-q11EdgeS001G005082F01AtanDown ^ 2) 2 4 = q11EdgeS001G005082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge8 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (-31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F01AtanH2 = N3.frac (298842556034567548661045919571660350836432202742190871790436864439810133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5abd0aecb327ec35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F01AtanH3 = N3.frac (565006174980392669170978990466879066849139152479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aaf6f99a81be9a1a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31621817514417600625 : Int) * (565006174980392669170978990466879066849139152479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-17866522159749076444388742642662814571290922987799176007993200699375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH3) = N3.frac (-17866522159749076444388742642662814571290922987799176007993200699375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-17866522159749076444388742642662814571290922987799176007993200699375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298842556034567548661045919571660350836432202742190871790436864439810133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH3)) = N3.frac (298842556034567548661045919571660350836432202742190871790436864439810133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298842556034567548661045919571660350836432202742190871790436864439810133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298842556034567548661045919571660350836432202742190871790436864439810133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH3)) = q11EdgeS001G005082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F01AtanDown ^ 2) 2 3 q11EdgeS001G005082F01AtanH3 q11EdgeS001G005082F01AtanH2 q11EdgeS001G005082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_647504545aec38d8 : q11EdgeS001G005082F01AtanH1 = N3.frac (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanH1_exact : hsum (-q11EdgeS001G005082F01AtanDown ^ 2) 1 5 = q11EdgeS001G005082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge8 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (-31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F01AtanH1 = N3.frac (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_647504545aec38d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F01AtanH2 = N3.frac (298842556034567548661045919571660350836432202742190871790436864439810133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5abd0aecb327ec35
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31621817514417600625 : Int) * (298842556034567548661045919571660350836432202742190871790436864439810133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-1889988954493442267568508407798987069861140294548724699389806119916602633229434869684426625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH2) = N3.frac (-1889988954493442267568508407798987069861140294548724699389806119916602633229434869684426625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-1889988954493442267568508407798987069861140294548724699389806119916602633229434869684426625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH2)) = N3.frac (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH2)) = q11EdgeS001G005082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F01AtanDown ^ 2) 1 4 q11EdgeS001G005082F01AtanH2 q11EdgeS001G005082F01AtanH1 q11EdgeS001G005082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9463ddce71928aa4 : q11EdgeS001G005082F01AtanH0 = N3.frac (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanH0_exact : hsum (-q11EdgeS001G005082F01AtanDown ^ 2) 0 6 = q11EdgeS001G005082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge8 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (-31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F01AtanH0 = N3.frac (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9463ddce71928aa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F01AtanH1 = N3.frac (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_647504545aec38d8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31621817514417600625 : Int) * (7526994979577767132580606755953262696176366042694751657651785294693876681292063031184152275071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-238017261676145586845894528522819725335557977534472205293471861321573652480467526994471445900444989873658821519375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH1) = N3.frac (-238017261676145586845894528522819725335557977534472205293471861321573652480467526994471445900444989873658821519375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-238017261676145586845894528522819725335557977534472205293471861321573652480467526994471445900444989873658821519375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH1)) = N3.frac (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F01AtanDown ^ 2)) * q11EdgeS001G005082F01AtanH1)) = q11EdgeS001G005082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F01AtanDown ^ 2) 0 5 q11EdgeS001G005082F01AtanH1 q11EdgeS001G005082F01AtanH0 q11EdgeS001G005082F01AtanH1_exact hBridge33
theorem q11EdgeS001G005082F01AtanP0_exact : (q11EdgeS001G005082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb5ed2f5271acf8d : q11EdgeS001G005082F01AtanP1 = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanP1_exact : (q11EdgeS001G005082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G005082F01AtanP1 = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cb5ed2f5271acf8d
  have hBridge2 : q11EdgeS001G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge10 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (31621817514417600625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01AtanP0 * (q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31621817514417600625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (31621817514417600625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F01AtanP0 * (q11EdgeS001G005082F01AtanDown ^ 2)) = q11EdgeS001G005082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01AtanDown ^ 2) 0 q11EdgeS001G005082F01AtanP0 q11EdgeS001G005082F01AtanP1 q11EdgeS001G005082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_73a59468e2ce2aeb : q11EdgeS001G005082F01AtanP2 = N3.frac (999939342915127721711139082782000390625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanP2_exact : (q11EdgeS001G005082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G005082F01AtanP2 = N3.frac (999939342915127721711139082782000390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_73a59468e2ce2aeb
  have hBridge2 : q11EdgeS001G005082F01AtanP1 = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cb5ed2f5271acf8d
  have hBridge3 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge10 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31621817514417600625 : Int) * (31621817514417600625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (999939342915127721711139082782000390625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01AtanP1 * (q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (999939342915127721711139082782000390625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (999939342915127721711139082782000390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (999939342915127721711139082782000390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F01AtanP1 * (q11EdgeS001G005082F01AtanDown ^ 2)) = q11EdgeS001G005082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01AtanDown ^ 2) 1 q11EdgeS001G005082F01AtanP1 q11EdgeS001G005082F01AtanP2 q11EdgeS001G005082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c8cfb4f90e56eb3 : q11EdgeS001G005082F01AtanP3 = N3.frac (31619899427148812900515662555347153546652156508125244140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanP3_exact : (q11EdgeS001G005082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G005082F01AtanP3 = N3.frac (31619899427148812900515662555347153546652156508125244140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9c8cfb4f90e56eb3
  have hBridge2 : q11EdgeS001G005082F01AtanP2 = N3.frac (999939342915127721711139082782000390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_73a59468e2ce2aeb
  have hBridge3 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge10 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (999939342915127721711139082782000390625 : Int) * (31621817514417600625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (31619899427148812900515662555347153546652156508125244140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01AtanP2 * (q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (31619899427148812900515662555347153546652156508125244140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31619899427148812900515662555347153546652156508125244140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (31619899427148812900515662555347153546652156508125244140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F01AtanP2 * (q11EdgeS001G005082F01AtanDown ^ 2)) = q11EdgeS001G005082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01AtanDown ^ 2) 2 q11EdgeS001G005082F01AtanP2 q11EdgeS001G005082F01AtanP3 q11EdgeS001G005082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df7e883449c3bb2d : q11EdgeS001G005082F01AtanP4 = N3.frac (999878689509537388625049804059254017876974447147556835686932423437652587890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanP4_exact : (q11EdgeS001G005082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G005082F01AtanP4 = N3.frac (999878689509537388625049804059254017876974447147556835686932423437652587890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_df7e883449c3bb2d
  have hBridge2 : q11EdgeS001G005082F01AtanP3 = N3.frac (31619899427148812900515662555347153546652156508125244140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9c8cfb4f90e56eb3
  have hBridge3 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge10 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31619899427148812900515662555347153546652156508125244140625 : Int) * (31621817514417600625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (999878689509537388625049804059254017876974447147556835686932423437652587890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01AtanP3 * (q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (999878689509537388625049804059254017876974447147556835686932423437652587890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (999878689509537388625049804059254017876974447147556835686932423437652587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (999878689509537388625049804059254017876974447147556835686932423437652587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F01AtanP3 * (q11EdgeS001G005082F01AtanDown ^ 2)) = q11EdgeS001G005082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01AtanDown ^ 2) 3 q11EdgeS001G005082F01AtanP3 q11EdgeS001G005082F01AtanP4 q11EdgeS001G005082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e4b749e9264c181 : q11EdgeS001G005082F01AtanP5 = N3.frac (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanP5_exact : (q11EdgeS001G005082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G005082F01AtanP5 = N3.frac (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9e4b749e9264c181
  have hBridge2 : q11EdgeS001G005082F01AtanP4 = N3.frac (999878689509537388625049804059254017876974447147556835686932423437652587890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_df7e883449c3bb2d
  have hBridge3 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge10 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (999878689509537388625049804059254017876974447147556835686932423437652587890625 : Int) * (31621817514417600625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01AtanP4 * (q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F01AtanP4 * (q11EdgeS001G005082F01AtanDown ^ 2)) = q11EdgeS001G005082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01AtanDown ^ 2) 4 q11EdgeS001G005082F01AtanP4 q11EdgeS001G005082F01AtanP5 q11EdgeS001G005082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a59e88f2a39e79a5 : q11EdgeS001G005082F01AtanP6 = N3.frac (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanP6_exact : (q11EdgeS001G005082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G005082F01AtanP6 = N3.frac (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a59e88f2a39e79a5
  have hBridge2 : q11EdgeS001G005082F01AtanP5 = N3.frac (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9e4b749e9264c181
  have hBridge3 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5623327975 : Int) * (5623327975 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (31621817514417600625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F01AtanDown ^ 2) = (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanDown) := pow_two q11EdgeS001G005082F01AtanDown
  have hBridge10 : (q11EdgeS001G005082F01AtanDown ^ 2) = N3.frac (31621817514417600625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31617981456225607431324788030073875685108251685040265791273309130201111975167518310642242431640625 : Int) * (31621817514417600625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F01AtanP5 * (q11EdgeS001G005082F01AtanDown ^ 2)) = N3.frac (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F01AtanP5 * (q11EdgeS001G005082F01AtanDown ^ 2)) = q11EdgeS001G005082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F01AtanDown ^ 2) 5 q11EdgeS001G005082F01AtanP5 q11EdgeS001G005082F01AtanP6 q11EdgeS001G005082F01AtanP5_exact hBridge19
def q11EdgeS001G005082F01AtanSeries : QI := ⟨((9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Rat) / (9009 * 2 ^ 494)), ((9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS001G005082F01AtanShifted : QI := ⟨((9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Rat) / (9009 * 2 ^ 494)), ((9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS001G005082F01AtanPositive : QI := ⟨((68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813 : Rat) / (859165191650390625 * 2 ^ 494)), ((68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G005082F01AtanValue : QI := ⟨((1704618651391 : Rat) / 1099511627776), ((1704618651393 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_50bb37249c11d6cd : q11EdgeS001G005082F01AtanSeries.lo = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b66153e72882afb0 : q11EdgeS001G005082F01AtanSeries.hi = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanSeries_exact : atser q11EdgeS001G005082F01AtanRatio = q11EdgeS001G005082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082F01AtanRatio q11EdgeS001G005082F01AtanDown q11EdgeS001G005082F01AtanUp q11EdgeS001G005082F01AtanH0 q11EdgeS001G005082F01AtanP6 q11EdgeS001G005082F01AtanSeries
    q11EdgeS001G005082F01AtanDown_exact q11EdgeS001G005082F01AtanUp_exact q11EdgeS001G005082F01AtanH0_exact q11EdgeS001G005082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F01AtanDown = N3.frac (5623327975) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G005082F01AtanUp = N3.frac (22493311901) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082F01AtanH0 = N3.frac (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9463ddce71928aa4
  have hBridge7 : q11EdgeS001G005082F01AtanP6 = N3.frac (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a59e88f2a39e79a5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5623327975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5623327975 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (5623327975 : Int) * (1706361376119659735294990029808947453207180649174500186600216986210071250575492467079885935718802463702563416008644593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (9595429661793179536965412311970738118924942415381627555951720319625282890104401639532089142136593627637546936452973981649389175 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanH0) = N3.frac (9595429661793179536965412311970738118924942415381627555951720319625282890104401639532089142136593627637546936452973981649389175) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5623327975 : Int) * (999818039783005826224512958156053516912566231402199797690031513158731482437217554335907494439310607969760894775390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5622304753021439592196292348348940157251569318084313598889694586577075360702426654458191160492732281510614393651485443115234375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanP6) = N3.frac (5622304753021439592196292348348940157251569318084313598889694586577075360702426654458191160492732281510614393651485443115234375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5622304753021439592196292348348940157251569318084313598889694586577075360702426654458191160492732281510614393651485443115234375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5622304753021439592196292348348940157251569318084313598889694586577075360702426654458191160492732281510614393651485443115234375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanP6) / (13 : Rat)) = N3.frac (5622304753021439592196292348348940157251569318084313598889694586577075360702426654458191160492732281510614393651485443115234375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((9595429661793179536965412311970738118924942415381627555951720319625282890104401639532089142136593627637546936452973981649389175 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5622304753021439592196292348348940157251569318084313598889694586577075360702426654458191160492732281510614393651485443115234375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanH0) - ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanP6) / (13 : Rat))) = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((9595429661793179536965412311970738118924942415381627555951720319625282890104401639532089142136593627637546936452973981649389175 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5622304753021439592196292348348940157251569318084313598889694586577075360702426654458191160492732281510614393651485443115234375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9425132168105747920388128679024630704472599371151413809557126314049765605999456390067205498596167429216331800867241792198646178689327902793353638708275 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanH0) + ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanP6) / (13 : Rat))) = N3.frac (9425132168105747920388128679024630704472599371151413809557126314049765605999456390067205498596167429216331800867241792198646178689327902793353638708275) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22493311901 : Int) * 274877906944 - (5623327975 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G005082F01AtanUp - q11EdgeS001G005082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((9425132168105747920388128679024630704472599371151413809557126314049765605999456390067205498596167429216331800867241792198646178689327902793353638708275 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanH0) + ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F01AtanUp - q11EdgeS001G005082F01AtanDown)) = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082F01AtanSeries.lo = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_50bb37249c11d6cd
  have hBridge52 : q11EdgeS001G005082F01AtanSeries.hi = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b66153e72882afb0
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanH0) - ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanP6) / (13 : Rat))) = q11EdgeS001G005082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanH0) + ((q11EdgeS001G005082F01AtanDown * q11EdgeS001G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F01AtanUp - q11EdgeS001G005082F01AtanDown)) = q11EdgeS001G005082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c037247bd88db23b : q11EdgeS001G005082F01AtanShifted.lo = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ac9e6c56528e0fa : q11EdgeS001G005082F01AtanShifted.hi = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanShifted_exact : atanS q11EdgeS001G005082F01AtanReduced = q11EdgeS001G005082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082F01AtanReduced q11EdgeS001G005082F01AtanRatio q11EdgeS001G005082F01AtanIndex q11EdgeS001G005082F01AtanSeries q11EdgeS001G005082F01AtanShifted
    q11EdgeS001G005082F01AtanIndex_exact q11EdgeS001G005082F01AtanRatio_exact q11EdgeS001G005082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F01AtanSeries.lo = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_50bb37249c11d6cd
  have hBridge5 : q11EdgeS001G005082F01AtanSeries.hi = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b66153e72882afb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082F01AtanSeries.lo) = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082F01AtanSeries.hi) = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082F01AtanShifted.lo = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c037247bd88db23b
  have hBridge17 : q11EdgeS001G005082F01AtanShifted.hi = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ac9e6c56528e0fa
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082F01AtanSeries.lo) = q11EdgeS001G005082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082F01AtanSeries.hi) = q11EdgeS001G005082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a2ec59cca128d2d4 : q11EdgeS001G005082F01AtanPositive.lo = N3.frac (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b85c6112d6c433e : q11EdgeS001G005082F01AtanPositive.hi = N3.frac (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F01AtanPositive_exact : atanP q11EdgeS001G005082F01AtanMagnitude = q11EdgeS001G005082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082F01AtanMagnitude q11EdgeS001G005082F01AtanReduced q11EdgeS001G005082F01AtanShifted q11EdgeS001G005082F01AtanPositive
    q11EdgeS001G005082F01AtanReduced_exact q11EdgeS001G005082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F01AtanMagnitude = N3.frac (19540226115109030796581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (19540226115109030796581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19140481001459030796580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082F01AtanShifted.lo = N3.frac (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c037247bd88db23b
  have hBridge24 : q11EdgeS001G005082F01AtanShifted.hi = N3.frac (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ac9e6c56528e0fa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (9425132168524825684687592517549997628329433473550898930736777411974626099082232668250476019635889360472670742444004003856300706497533549261973762606131 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F01AtanShifted.hi) = N3.frac (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (9425132168105747920380336164636942989197815309956602178499175638974900747351395273370209672146233865873252747918798865256472467139726943969195923864525 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F01AtanShifted.lo) = N3.frac (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082F01AtanPositive.lo = N3.frac (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a2ec59cca128d2d4
  have hBridge46 : q11EdgeS001G005082F01AtanPositive.hi = N3.frac (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b85c6112d6c433e
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F01AtanShifted.hi) = q11EdgeS001G005082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F01AtanShifted.lo) = q11EdgeS001G005082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082F01AtanValue_exact : atanI q11EdgeS001G005082F01AtanArgument = q11EdgeS001G005082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082F01AtanArgument q11EdgeS001G005082F01AtanMagnitude q11EdgeS001G005082F01AtanPositive q11EdgeS001G005082F01AtanValue
    q11EdgeS001G005082F01AtanMagnitude_exact q11EdgeS001G005082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F01AtanArgument = N3.frac (19540226115109030796581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (19540226115109030796581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540226115109030796581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F01AtanPositive.lo = N3.frac (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a2ec59cca128d2d4
  have hBridge10 : q11EdgeS001G005082F01AtanPositive.hi = N3.frac (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b85c6112d6c433e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704618651391 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27083573610101731750730495131597412897363373763408473721906294660199126224000279763651758696351895894343855306697195094124761738210878990098366934171384978296052645888 rfl
  have hInt13 : (68127419796787805879303710661243791976043256946737461662603036908773866650504083058907361969564971005772207266806498069425903537427815860005380545780714607666387914813 : Int) * 1099511627776 < ((1704618651391 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16859914967705727643827019623412954678400877279198909243859556979277395643229827223322987682552790305935645978416480320976942656937102513533458371428615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G005082F01AtanPositive.lo) = N3.frac (1704618651391) 1099511627776 := root129_rdn_cert (1704618651391 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704618651393 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27083573852500719389094613044919392490177389373153855784070187942197189667145933629073481735971313101161770322947863291112304902493816450604020231466226466087675887615 rfl
  have hInt17 : (68127419796827772249563106329927912761397584643841132194046998103581146171661002736385775839152133913162622418161814531986275141997706308661087149606659555162574385091 : Int) * 1099511627776 ≤ (1704618651393 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16859914725306740005462901710090975085586861669453527181695663697279332200084173357901264642933373099117730962165812123989399492654165053027805074133773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G005082F01AtanPositive.hi) = N3.frac (1704618651393) 1099511627776 := root129_rup_cert (1704618651393 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082F01AtanValue.lo = N3.frac (1704618651391) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082F01AtanValue.hi = N3.frac (1704618651393) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704618651391 : Int) * 1099511627776 = (1704618651391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082F01AtanPositive.lo) = q11EdgeS001G005082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704618651393 : Int) * 1099511627776 = (1704618651393 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082F01AtanPositive.hi) = q11EdgeS001G005082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082F01 : EV := ⟨⟨((1689837629229 : Rat) / 1099511627776), ((844918814617 : Rat) / 549755813888)⟩, ⟨((1497566058545 : Rat) / 1099511627776), ((748783029273 : Rat) / 549755813888)⟩, ⟨((1704618651391 : Rat) / 1099511627776), ((1704618651393 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082F01AtU_exact : edge q11EdgeS001G005082F01U q11EdgeS001G005082Y = q11EdgeS001G005082F01 := by
  refine q11Edge082_exact q11EdgeS001G005082F01U q11EdgeS001G005082Y q11EdgeS001G005082F01LogArgument q11EdgeS001G005082F01AtanArgument q11EdgeS001G005082F01LogValue q11EdgeS001G005082F01AtanValue q11EdgeS001G005082F01
    q11EdgeS001G005082F01LogArgument_exact q11EdgeS001G005082F01AtanArgument_exact q11EdgeS001G005082F01LogValue_exact q11EdgeS001G005082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F01U = N3.frac (19540226115109030796581) (5006094321461720845000) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (5006094321461720845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006094321461720844999 rfl
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (19540226115109030796581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540226115109030796581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082F01LogValue.lo = N3.frac (1497566058545) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G005082F01LogValue.hi = N3.frac (748783029273) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497566058545 : Int) * (1099511627776 : Int) = (1497566058545 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.lo) = N3.frac (1497566058545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748783029273 : Int) * (549755813888 : Int) = (748783029273 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.hi) = N3.frac (748783029273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082F01AtanValue.lo = N3.frac (1704618651391) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082F01AtanValue.hi = N3.frac (1704618651393) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497566058545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398054430769 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.lo) - (1 : Rat)) = N3.frac (398054430769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19540226115109030796581 : Int) * (398054430769 : Int) * (5504258916190566897960060190720000 : Int) = (7778073583347273524104340586400789 : Int) * 5006094321461720845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.lo) - (1 : Rat))) = N3.frac (7778073583347273524104340586400789) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1704618651391 : Int) * (8600404556547760778062594048 : Int) = (1064707775828445352479921875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.lo) = N3.frac (1064707775828445352479921875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7778073583347273524104340586400789 : Int) * 8600404556547760778062594048 + (1064707775828445352479921875 : Int) * 5504258916190566897960060190720000) * (5504258916190566897960060190720000 : Int) = (8459486559877478549691490586400789 : Int) * 5504258916190566897960060190720000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.lo)) = N3.frac (8459486559877478549691490586400789) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748783029273 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199027215385 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.hi) - (1 : Rat)) = N3.frac (199027215385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550425891619056689796006019072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19540226115109030796581 : Int) * (199027215385 : Int) * (550425891619056689796006019072000 : Int) = (777807358336681375021944961719737 : Int) * 5006094321461720845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.hi) - (1 : Rat))) = N3.frac (777807358336681375021944961719737) (550425891619056689796006019072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1704618651393 : Int) * (8600404556547760778062594048 : Int) = (1064707775829694555960078125 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.hi) = N3.frac (1064707775829694555960078125) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550425891619056689796006019072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550425891619056689796006019072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((777807358336681375021944961719737 : Int) * 8600404556547760778062594048 + (1064707775829694555960078125 : Int) * 550425891619056689796006019072000) * (550425891619056689796006019072000 : Int) = (845948655989781826603389961719737 : Int) * 550425891619056689796006019072000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.hi)) = N3.frac (845948655989781826603389961719737) (550425891619056689796006019072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504258916190566897960060190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1689837629229 : Int) * 5504258916190566897960060190720000 ≤ (8459486559877478549691490586400789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028360471461648252885895965835264 rfl
  have hInt80 : (8459486559877478549691490586400789 : Int) * 1099511627776 < ((1689837629229 : Int)+1) * 5504258916190566897960060190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3475898444728918645074164224884735 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.lo))) = N3.frac (1689837629229) 1099511627776 := root129_rdn_cert (1689837629229 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550425891619056689796006019072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1689837629234 : Int)-1) * 550425891619056689796006019072000 < (845948655989781826603389961719737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237507943084364309339694444838911 rfl
  have hInt84 : (845948655989781826603389961719737 : Int) * 1099511627776 ≤ (1689837629234 : Int) * 550425891619056689796006019072000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312917948534692380456311574233088 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.hi))) = N3.frac (1689837629234) 1099511627776 := root129_rup_cert (1689837629234 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082F01.g.lo = N3.frac (1689837629229) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1689837629229 : Int) * 1099511627776 = (1689837629229 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.lo))) = q11EdgeS001G005082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082F01.g.hi = N3.frac (844918814617) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1689837629234 : Int) * 549755813888 = (844918814617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F01AtanValue.hi))) = q11EdgeS001G005082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082F01.l.lo = N3.frac (1497566058545) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497566058545 : Int) * 1099511627776 = (1497566058545 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.lo) = q11EdgeS001G005082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082F01.l.hi = N3.frac (748783029273) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748783029273 : Int) * 549755813888 = (748783029273 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F01LogValue.hi) = q11EdgeS001G005082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082F01.a.lo = N3.frac (1704618651391) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704618651391 : Int) * 1099511627776 = (1704618651391 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082F01AtanValue.lo = q11EdgeS001G005082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082F01.a.hi = N3.frac (1704618651393) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704618651393 : Int) * 1099511627776 = (1704618651393 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082F01AtanValue.hi = q11EdgeS001G005082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082F01_exact : edge (q11EdgeS001G005082X + frequencyEdge 1) q11EdgeS001G005082Y = q11EdgeS001G005082F01 := by
  rw [q11EdgeS001G005082F01U_exact]
  exact q11EdgeS001G005082F01AtU_exact

end Li2Lean.P0.Q11Data
end
