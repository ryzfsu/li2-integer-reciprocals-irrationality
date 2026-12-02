/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G034.Coordinates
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
def q11EdgeS000G034082F01U : Rat := ((4884181953052127699821 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082F01LogArgument : Rat := ((23860973349039009417742601357914628283432041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082F01AtanArgument : Rat := ((4884181953052127699821 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082F01U_exact : q11EdgeS000G034082X + frequencyEdge 1 = q11EdgeS000G034082F01U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 2 + (3 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (4884181953052127699821 : Int) * 1250875650505354645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G034082X + frequencyEdge 1) = N3.frac (4884181953052127699821) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082F01U = N3.frac (4884181953052127699821) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4884181953052127699821 : Int) * 1250875650505354645000 = (4884181953052127699821 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X + frequencyEdge 1) = q11EdgeS000G034082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082F01LogArgument_exact : q11EdgeS000G034082F01U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082F01LogArgument := by
  have hBridge1 : q11EdgeS000G034082F01U = N3.frac (4884181953052127699821) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4884181953052127699821 : Int) * (4884181953052127699821 : Int) * (1564689893027194140345171817223076025000000 : Int) = (23855233350520096550436976357914628283432041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082F01U * q11EdgeS000G034082F01U) = N3.frac (23855233350520096550436976357914628283432041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01U ^ 2) = (q11EdgeS000G034082F01U * q11EdgeS000G034082F01U) := pow_two q11EdgeS000G034082F01U
  have hBridge8 : (q11EdgeS000G034082F01U ^ 2) = N3.frac (23855233350520096550436976357914628283432041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt10 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15152555585000000 : Int) * (15152555585000000 : Int) * (62587595721087765613806872688923041 : Int) = (229599940756514692225000000000000 : Int) * 250175130101070929 * 250175130101070929 := rfl
  have hBridge14 : (q11EdgeS000G034082Y * q11EdgeS000G034082Y) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G034082Y ^ 2) = (q11EdgeS000G034082Y * q11EdgeS000G034082Y) := pow_two q11EdgeS000G034082Y
  have hBridge16 : (q11EdgeS000G034082Y ^ 2) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := hBridge15.trans hBridge14
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23855233350520096550436976357914628283432041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (23860973349039009417742601357914628283432041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082F01U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (23860973349039009417742601357914628283432041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082F01LogArgument = N3.frac (23860973349039009417742601357914628283432041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23860973349039009417742601357914628283432041 : Int) * 1564689893027194140345171817223076025000000 = (23860973349039009417742601357914628283432041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082F01U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082F01AtanArgument_exact : q11EdgeS000G034082F01U / q11EdgeS000G034082Y = q11EdgeS000G034082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G034082F01U = N3.frac (4884181953052127699821) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4884181953052127699821 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (4884181953052127699821 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082F01U / q11EdgeS000G034082Y) = N3.frac (4884181953052127699821) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082F01AtanArgument = N3.frac (4884181953052127699821) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884181953052127699821 : Int) * 75762777925000000000 = (4884181953052127699821 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082F01U / q11EdgeS000G034082Y) = q11EdgeS000G034082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082F01LogK : Int := 4
def q11EdgeS000G034082F01LogDown : Rat := ((523973986879 : Rat) / 549755813888)
def q11EdgeS000G034082F01LogUp : Rat := ((1047947973759 : Rat) / 1099511627776)
def q11EdgeS000G034082F01LogY : Rat := ((-25781827009 : Rat) / 1073729800767)
theorem q11EdgeS000G034082F01LogK_exact : logRed q11EdgeS000G034082F01LogArgument = q11EdgeS000G034082F01LogK := by
  have hBridge1 : q11EdgeS000G034082F01LogArgument = N3.frac (23860973349039009417742601357914628283432041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-127545018952599521027134327361444990374439 : Int) * 23860973349039009417742601357914628283432041 + (1945016908201988021436366638540511718644824 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082F01LogArgument.num = (23860973349039009417742601357914628283432041 : Int) ∧ q11EdgeS000G034082F01LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (-127545018952599521027134327361444990374439) (1945016908201988021436366638540511718644824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23860973349039009417742601357914628283432041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23860973349039009417742601357914628283432041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23860973349039009417742601357914628283432041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25035038288435106245522749075569216400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23860973349039009417742601357914628283432041 : Int) * 1 * (25035038288435106245522749075569216400000000 : Int) = (23860973349039009417742601357914628283432041 : Int) * 1564689893027194140345171817223076025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082F01LogArgument / pow2z (4 : Int)) = N3.frac (23860973349039009417742601357914628283432041) (25035038288435106245522749075569216400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25035038288435106245522749075569216400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25035038288435106245522749075569216399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23860973349039009417742601357914628283432041 : Int) * 3 ≤ (4 : Int) * 25035038288435106245522749075569216400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28557233106623396728863192228532980749703877 rfl
  have hBridge42 : (q11EdgeS000G034082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25035038288435106245522749075569216400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25035038288435106245522749075569216399999999 rfl
  have hInt45 : (2 : Int) * 25035038288435106245522749075569216400000000 ≤ (23860973349039009417742601357914628283432041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21512843470246815762182305922605452050296123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G034082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23860973349039009417742601357914628283432041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G034082F01LogDown_exact : rdn (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK) = q11EdgeS000G034082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogArgument = N3.frac (23860973349039009417742601357914628283432041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25035038288435106245522749075569216400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23860973349039009417742601357914628283432041 : Int) * 1 * (25035038288435106245522749075569216400000000 : Int) = (23860973349039009417742601357914628283432041 : Int) * 1564689893027194140345171817223076025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK) = N3.frac (23860973349039009417742601357914628283432041) (25035038288435106245522749075569216400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25035038288435106245522749075569216400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047947973758 : Int) * 25035038288435106245522749075569216400000000 ≤ (23860973349039009417742601357914628283432041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2117495555745841184752977898508860583970816 rfl
  have hInt18 : (23860973349039009417742601357914628283432041 : Int) * 1099511627776 < ((1047947973758 : Int)+1) * 25035038288435106245522749075569216400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22917542732689265060769771177060355816029183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK)) = N3.frac (1047947973758) 1099511627776 := root129_rdn_cert (1047947973758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F01LogDown = N3.frac (523973986879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047947973758 : Int) * 549755813888 = (523973986879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK)) = q11EdgeS000G034082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F01LogUp_exact : rup (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK) = q11EdgeS000G034082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogArgument = N3.frac (23860973349039009417742601357914628283432041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25035038288435106245522749075569216400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23860973349039009417742601357914628283432041 : Int) * 1 * (25035038288435106245522749075569216400000000 : Int) = (23860973349039009417742601357914628283432041 : Int) * 1564689893027194140345171817223076025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK) = N3.frac (23860973349039009417742601357914628283432041) (25035038288435106245522749075569216400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25035038288435106245522749075569216400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047947973759 : Int)-1) * 25035038288435106245522749075569216400000000 < (23860973349039009417742601357914628283432041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2117495555745841184752977898508860583970815 rfl
  have hInt18 : (23860973349039009417742601357914628283432041 : Int) * 1099511627776 ≤ (1047947973759 : Int) * 25035038288435106245522749075569216400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22917542732689265060769771177060355816029184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK)) = N3.frac (1047947973759) 1099511627776 := root129_rup_cert (1047947973759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F01LogUp = N3.frac (1047947973759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047947973759 : Int) * 1099511627776 = (1047947973759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082F01LogArgument / pow2z q11EdgeS000G034082F01LogK)) = q11EdgeS000G034082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F01LogY_exact : logCoordinate q11EdgeS000G034082F01LogDown = q11EdgeS000G034082F01LogY := by
  have hBridge1 : q11EdgeS000G034082F01LogDown = N3.frac (523973986879) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523973986879 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25781827009 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082F01LogDown - (1 : Rat)) = N3.frac (-25781827009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523973986879 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073729800767 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082F01LogDown + (1 : Rat)) = N3.frac (1073729800767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25781827009 : Int) * 549755813888 * (1073729800767 : Int) = (-25781827009 : Int) * 549755813888 * (1073729800767 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082F01LogDown - (1 : Rat)) / (q11EdgeS000G034082F01LogDown + (1 : Rat))) = N3.frac (-25781827009) (1073729800767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082F01LogDown = ((q11EdgeS000G034082F01LogDown - (1 : Rat)) / (q11EdgeS000G034082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082F01LogDown = N3.frac (-25781827009) (1073729800767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt23 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25781827009 : Int) * 1073729800767 = (-25781827009 : Int) * 1073729800767 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082F01LogDown = q11EdgeS000G034082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082F01LogH0 : Rat := ((261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276 : Rat) / 261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955)
def q11EdgeS000G034082F01LogH1 : Rat := ((75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041 : Rat) / 226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595)
def q11EdgeS000G034082F01LogH2 : Rat := ((39347614427972621535686929459835556204579490376789802700942524522191166496 : Rat) / 196657048146373926155856737006129146390521137308729985801508882202630301355)
def q11EdgeS000G034082F01LogH3 : Rat := ((4875804187382970495434746148713629072214068179645 : Rat) / 34115323822548277325036876491759047691533781053039)
def q11EdgeS000G034082F01LogH4 : Rat := ((469919809594142765505404 : Rat) / 4227284178535518883890393)
def q11EdgeS000G034082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F01LogP1 : Rat := ((664702603922001886081 : Rat) / 1152895685055141513788289)
def q11EdgeS000G034082F01LogP2 : Rat := ((441829551660689717147987815622921301538561 : Rat) / 1329168460618764051624813369808794065903913547521)
def q11EdgeS000G034082F01LogP3 : Rat := ((293685253478551107721079782212607029795170119487867569150669441 : Rat) / 1532392582958757866149533015632175166679385485522571317933835445734781569)
def q11EdgeS000G034082F01LogP4 : Rat := ((195213352720686083592135816605380353002848532058632813405800509178924838865769950721 : Rat) / 1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441)
def q11EdgeS000G034082F01LogP5 : Rat := ((129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401 : Rat) / 2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449)
def q11EdgeS000G034082F01LogP6 : Rat := ((86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481 : Rat) / 2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761)
theorem q11EdgeS000G034082F01LogH6_exact : hsum (q11EdgeS000G034082F01LogY ^ 2) 6 0 = q11EdgeS000G034082F01LogH6 := by
  have hBridge1 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt2 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge6 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge8 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082F01LogH5_exact : hsum (q11EdgeS000G034082F01LogY ^ 2) 5 1 = q11EdgeS000G034082F01LogH5 := by
  have hBridge1 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt2 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge6 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge8 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (664702603922001886081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1152895685055141513788289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH6)) = q11EdgeS000G034082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 5 0 q11EdgeS000G034082F01LogH6 q11EdgeS000G034082F01LogH5 q11EdgeS000G034082F01LogH6_exact hBridge32
theorem q11EdgeS000G034082F01LogH4_exact : hsum (q11EdgeS000G034082F01LogY ^ 2) 4 2 = q11EdgeS000G034082F01LogH4 := by
  have hBridge1 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt2 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge6 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge8 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogH4 = N3.frac (469919809594142765505404) (4227284178535518883890393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12681852535606556651671179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (664702603922001886081 : Int) * (1 : Int) * (12681852535606556651671179 : Int) = (664702603922001886081 : Int) * 1152895685055141513788289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH5) = N3.frac (664702603922001886081) (12681852535606556651671179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12681852535606556651671179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4227284178535518883890393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12681852535606556651671179 + (664702603922001886081 : Int) * 9) * (4227284178535518883890393 : Int) = (469919809594142765505404 : Int) * 9 * 12681852535606556651671179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH5)) = N3.frac (469919809594142765505404) (4227284178535518883890393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4227284178535518883890393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4227284178535518883890393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (469919809594142765505404 : Int) * 4227284178535518883890393 = (469919809594142765505404 : Int) * 4227284178535518883890393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH5)) = q11EdgeS000G034082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 4 1 q11EdgeS000G034082F01LogH5 q11EdgeS000G034082F01LogH4 q11EdgeS000G034082F01LogH5_exact hBridge32
theorem q11EdgeS000G034082F01LogH3_exact : hsum (q11EdgeS000G034082F01LogY ^ 2) 3 3 = q11EdgeS000G034082F01LogH3 := by
  have hBridge1 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt2 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge6 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge8 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogH3 = N3.frac (4875804187382970495434746148713629072214068179645) (34115323822548277325036876491759047691533781053039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F01LogH4 = N3.frac (469919809594142765505404) (4227284178535518883890393) := rfl
  have hInt19 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4227284178535518883890393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4873617688935468189290982355965578241647683007577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (664702603922001886081 : Int) * (469919809594142765505404 : Int) * (4873617688935468189290982355965578241647683007577 : Int) = (312356921071758020537684678292975795197881724 : Int) * 1152895685055141513788289 * 4227284178535518883890393 := rfl
  have hBridge23 : ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH4) = N3.frac (312356921071758020537684678292975795197881724) (4873617688935468189290982355965578241647683007577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4873617688935468189290982355965578241647683007577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34115323822548277325036876491759047691533781053039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4873617688935468189290982355965578241647683007577 + (312356921071758020537684678292975795197881724 : Int) * 7) * (34115323822548277325036876491759047691533781053039 : Int) = (4875804187382970495434746148713629072214068179645 : Int) * 7 * 4873617688935468189290982355965578241647683007577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH4)) = N3.frac (4875804187382970495434746148713629072214068179645) (34115323822548277325036876491759047691533781053039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34115323822548277325036876491759047691533781053039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34115323822548277325036876491759047691533781053039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4875804187382970495434746148713629072214068179645 : Int) * 34115323822548277325036876491759047691533781053039 = (4875804187382970495434746148713629072214068179645 : Int) * 34115323822548277325036876491759047691533781053039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH4)) = q11EdgeS000G034082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 3 2 q11EdgeS000G034082F01LogH4 q11EdgeS000G034082F01LogH3 q11EdgeS000G034082F01LogH4_exact hBridge32
theorem q11EdgeS000G034082F01LogH2_exact : hsum (q11EdgeS000G034082F01LogY ^ 2) 2 4 = q11EdgeS000G034082F01LogH2 := by
  have hBridge1 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt2 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge6 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge8 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogH2 = N3.frac (39347614427972621535686929459835556204579490376789802700942524522191166496) (196657048146373926155856737006129146390521137308729985801508882202630301355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F01LogH3 = N3.frac (4875804187382970495434746148713629072214068179645) (34115323822548277325036876491759047691533781053039) := rfl
  have hInt19 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34115323822548277325036876491759047691533781053039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39331409629274785231171347401225829278104227461745997160301776440526060271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (664702603922001886081 : Int) * (4875804187382970495434746148713629072214068179645 : Int) * (39331409629274785231171347401225829278104227461745997160301776440526060271 : Int) = (3240959739567260903116411721945385295052583008761108128149616333021245 : Int) * 1152895685055141513788289 * 34115323822548277325036876491759047691533781053039 := rfl
  have hBridge23 : ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH3) = N3.frac (3240959739567260903116411721945385295052583008761108128149616333021245) (39331409629274785231171347401225829278104227461745997160301776440526060271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39331409629274785231171347401225829278104227461745997160301776440526060271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (196657048146373926155856737006129146390521137308729985801508882202630301355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39331409629274785231171347401225829278104227461745997160301776440526060271 + (3240959739567260903116411721945385295052583008761108128149616333021245 : Int) * 5) * (196657048146373926155856737006129146390521137308729985801508882202630301355 : Int) = (39347614427972621535686929459835556204579490376789802700942524522191166496 : Int) * 5 * 39331409629274785231171347401225829278104227461745997160301776440526060271 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH3)) = N3.frac (39347614427972621535686929459835556204579490376789802700942524522191166496) (196657048146373926155856737006129146390521137308729985801508882202630301355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196657048146373926155856737006129146390521137308729985801508882202630301355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196657048146373926155856737006129146390521137308729985801508882202630301355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39347614427972621535686929459835556204579490376789802700942524522191166496 : Int) * 196657048146373926155856737006129146390521137308729985801508882202630301355 = (39347614427972621535686929459835556204579490376789802700942524522191166496 : Int) * 196657048146373926155856737006129146390521137308729985801508882202630301355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH3)) = q11EdgeS000G034082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 2 3 q11EdgeS000G034082F01LogH3 q11EdgeS000G034082F01LogH2 q11EdgeS000G034082F01LogH3_exact hBridge32
theorem q11EdgeS000G034082F01LogH1_exact : hsum (q11EdgeS000G034082F01LogY ^ 2) 1 5 = q11EdgeS000G034082F01LogH1 := by
  have hBridge1 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt2 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge6 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge8 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogH1 = N3.frac (75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041) (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F01LogH2 = N3.frac (39347614427972621535686929459835556204579490376789802700942524522191166496) (196657048146373926155856737006129146390521137308729985801508882202630301355) := rfl
  have hInt19 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196657048146373926155856737006129146390521137308729985801508882202630301355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (664702603922001886081 : Int) * (39347614427972621535686929459835556204579490376789802700942524522191166496 : Int) * (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) = (26154461768392332262883684385963425773044773130593604656062914039648675239335437936149495942176 : Int) * 1152895685055141513788289 * 196657048146373926155856737006129146390521137308729985801508882202630301355 := rfl
  have hBridge23 : ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH2) = N3.frac (26154461768392332262883684385963425773044773130593604656062914039648675239335437936149495942176) (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 + (26154461768392332262883684385963425773044773130593604656062914039648675239335437936149495942176 : Int) * 3) * (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) = (75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041 : Int) * 3 * 226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH2)) = N3.frac (75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041) (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041 : Int) * 226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 = (75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041 : Int) * 226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH2)) = q11EdgeS000G034082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 1 4 q11EdgeS000G034082F01LogH2 q11EdgeS000G034082F01LogH1 q11EdgeS000G034082F01LogH2_exact hBridge32
theorem q11EdgeS000G034082F01LogH0_exact : hsum (q11EdgeS000G034082F01LogY ^ 2) 0 6 = q11EdgeS000G034082F01LogH0 := by
  have hBridge1 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt2 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge6 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge8 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F01LogH0 = N3.frac (261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276) (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F01LogH1 = N3.frac (75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041) (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595) := rfl
  have hInt19 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (664702603922001886081 : Int) * (75601175209646964063437337401315057289639827062371819107786893952076628444408200709266112075886041 : Int) * (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) = (50252298021415833857248896750688227019486964011580879967472568821912763040089355258379445028338142251369583001220095321 : Int) * 1152895685055141513788289 * 226725062243635715193523361150787281591600346867723676509392493114110939307506595813989887739831595 := rfl
  have hBridge23 : ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH1) = N3.frac (50252298021415833857248896750688227019486964011580879967472568821912763040089355258379445028338142251369583001220095321) (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 + (50252298021415833857248896750688227019486964011580879967472568821912763040089355258379445028338142251369583001220095321 : Int) * 1) * (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) = (261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276 : Int) * 1 * 261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH1)) = N3.frac (261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276) (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276 : Int) * 261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 = (261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276 : Int) * 261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F01LogY ^ 2) * q11EdgeS000G034082F01LogH1)) = q11EdgeS000G034082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 0 5 q11EdgeS000G034082F01LogH1 q11EdgeS000G034082F01LogH0 q11EdgeS000G034082F01LogH1_exact hBridge32
theorem q11EdgeS000G034082F01LogP0_exact : (q11EdgeS000G034082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F01LogP0 := by
  have hBridge1 : q11EdgeS000G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082F01LogP1_exact : (q11EdgeS000G034082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F01LogP1 := by
  have hBridge1 : q11EdgeS000G034082F01LogP1 = N3.frac (664702603922001886081) (1152895685055141513788289) := rfl
  have hBridge2 : q11EdgeS000G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt4 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge8 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge10 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (664702603922001886081 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1 * 1152895685055141513788289 := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogP0 * (q11EdgeS000G034082F01LogY ^ 2)) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (664702603922001886081 : Int) * 1152895685055141513788289 = (664702603922001886081 : Int) * 1152895685055141513788289 := rfl
  have hBridge19 : (q11EdgeS000G034082F01LogP0 * (q11EdgeS000G034082F01LogY ^ 2)) = q11EdgeS000G034082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 0 q11EdgeS000G034082F01LogP0 q11EdgeS000G034082F01LogP1 q11EdgeS000G034082F01LogP0_exact hBridge19
theorem q11EdgeS000G034082F01LogP2_exact : (q11EdgeS000G034082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F01LogP2 := by
  have hBridge1 : q11EdgeS000G034082F01LogP2 = N3.frac (441829551660689717147987815622921301538561) (1329168460618764051624813369808794065903913547521) := rfl
  have hBridge2 : q11EdgeS000G034082F01LogP1 = N3.frac (664702603922001886081) (1152895685055141513788289) := rfl
  have hBridge3 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt4 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge8 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge10 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge9.trans hBridge8
  have hInt11 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1329168460618764051624813369808794065903913547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (664702603922001886081 : Int) * (664702603922001886081 : Int) * (1329168460618764051624813369808794065903913547521 : Int) = (441829551660689717147987815622921301538561 : Int) * 1152895685055141513788289 * 1152895685055141513788289 := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogP1 * (q11EdgeS000G034082F01LogY ^ 2)) = N3.frac (441829551660689717147987815622921301538561) (1329168460618764051624813369808794065903913547521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1329168460618764051624813369808794065903913547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1329168460618764051624813369808794065903913547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (441829551660689717147987815622921301538561 : Int) * 1329168460618764051624813369808794065903913547521 = (441829551660689717147987815622921301538561 : Int) * 1329168460618764051624813369808794065903913547521 := rfl
  have hBridge19 : (q11EdgeS000G034082F01LogP1 * (q11EdgeS000G034082F01LogY ^ 2)) = q11EdgeS000G034082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 1 q11EdgeS000G034082F01LogP1 q11EdgeS000G034082F01LogP2 q11EdgeS000G034082F01LogP1_exact hBridge19
theorem q11EdgeS000G034082F01LogP3_exact : (q11EdgeS000G034082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F01LogP3 := by
  have hBridge1 : q11EdgeS000G034082F01LogP3 = N3.frac (293685253478551107721079782212607029795170119487867569150669441) (1532392582958757866149533015632175166679385485522571317933835445734781569) := rfl
  have hBridge2 : q11EdgeS000G034082F01LogP2 = N3.frac (441829551660689717147987815622921301538561) (1329168460618764051624813369808794065903913547521) := rfl
  have hBridge3 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt4 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge8 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge10 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge9.trans hBridge8
  have hInt11 : (1329168460618764051624813369808794065903913547521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532392582958757866149533015632175166679385485522571317933835445734781569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (441829551660689717147987815622921301538561 : Int) * (664702603922001886081 : Int) * (1532392582958757866149533015632175166679385485522571317933835445734781569 : Int) = (293685253478551107721079782212607029795170119487867569150669441 : Int) * 1329168460618764051624813369808794065903913547521 * 1152895685055141513788289 := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogP2 * (q11EdgeS000G034082F01LogY ^ 2)) = N3.frac (293685253478551107721079782212607029795170119487867569150669441) (1532392582958757866149533015632175166679385485522571317933835445734781569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532392582958757866149533015632175166679385485522571317933835445734781569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532392582958757866149533015632175166679385485522571317933835445734781569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (293685253478551107721079782212607029795170119487867569150669441 : Int) * 1532392582958757866149533015632175166679385485522571317933835445734781569 = (293685253478551107721079782212607029795170119487867569150669441 : Int) * 1532392582958757866149533015632175166679385485522571317933835445734781569 := rfl
  have hBridge19 : (q11EdgeS000G034082F01LogP2 * (q11EdgeS000G034082F01LogY ^ 2)) = q11EdgeS000G034082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 2 q11EdgeS000G034082F01LogP2 q11EdgeS000G034082F01LogP3 q11EdgeS000G034082F01LogP2_exact hBridge19
theorem q11EdgeS000G034082F01LogP4_exact : (q11EdgeS000G034082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F01LogP4 := by
  have hBridge1 : q11EdgeS000G034082F01LogP4 = N3.frac (195213352720686083592135816605380353002848532058632813405800509178924838865769950721) (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441) := rfl
  have hBridge2 : q11EdgeS000G034082F01LogP3 = N3.frac (293685253478551107721079782212607029795170119487867569150669441) (1532392582958757866149533015632175166679385485522571317933835445734781569) := rfl
  have hBridge3 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt4 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge8 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge10 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge9.trans hBridge8
  have hInt11 : (1532392582958757866149533015632175166679385485522571317933835445734781569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293685253478551107721079782212607029795170119487867569150669441 : Int) * (664702603922001886081 : Int) * (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 : Int) = (195213352720686083592135816605380353002848532058632813405800509178924838865769950721 : Int) * 1532392582958757866149533015632175166679385485522571317933835445734781569 * 1152895685055141513788289 := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogP3 * (q11EdgeS000G034082F01LogY ^ 2)) = N3.frac (195213352720686083592135816605380353002848532058632813405800509178924838865769950721) (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195213352720686083592135816605380353002848532058632813405800509178924838865769950721 : Int) * 1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 = (195213352720686083592135816605380353002848532058632813405800509178924838865769950721 : Int) * 1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 := rfl
  have hBridge19 : (q11EdgeS000G034082F01LogP3 * (q11EdgeS000G034082F01LogY ^ 2)) = q11EdgeS000G034082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 3 q11EdgeS000G034082F01LogP3 q11EdgeS000G034082F01LogP4 q11EdgeS000G034082F01LogP3_exact hBridge19
theorem q11EdgeS000G034082F01LogP5_exact : (q11EdgeS000G034082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F01LogP5 := by
  have hBridge1 : q11EdgeS000G034082F01LogP5 = N3.frac (129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401) (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449) := rfl
  have hBridge2 : q11EdgeS000G034082F01LogP4 = N3.frac (195213352720686083592135816605380353002848532058632813405800509178924838865769950721) (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441) := rfl
  have hBridge3 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt4 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge8 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge10 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge9.trans hBridge8
  have hInt11 : (1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195213352720686083592135816605380353002848532058632813405800509178924838865769950721 : Int) * (664702603922001886081 : Int) * (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 : Int) = (129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401 : Int) * 1766688796703654923585896320655485311103379326242002674099162284006059267331220227121999125245441 * 1152895685055141513788289 := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogP4 * (q11EdgeS000G034082F01LogY ^ 2)) = N3.frac (129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401) (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401 : Int) * 2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 = (129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401 : Int) * 2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 := rfl
  have hBridge19 : (q11EdgeS000G034082F01LogP4 * (q11EdgeS000G034082F01LogY ^ 2)) = q11EdgeS000G034082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 4 q11EdgeS000G034082F01LogP4 q11EdgeS000G034082F01LogP5 q11EdgeS000G034082F01LogP4_exact hBridge19
theorem q11EdgeS000G034082F01LogP6_exact : (q11EdgeS000G034082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F01LogP6 := by
  have hBridge1 : q11EdgeS000G034082F01LogP6 = N3.frac (86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481) (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761) := rfl
  have hBridge2 : q11EdgeS000G034082F01LogP5 = N3.frac (129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401) (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449) := rfl
  have hBridge3 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hInt4 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge8 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge10 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge9.trans hBridge8
  have hInt11 : (2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129758823873784251106236349483405394895326090035110098215670541388340143824031707973409334118016425814401 : Int) * (664702603922001886081 : Int) * (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 : Int) = (86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481 : Int) * 2036807890554903879774234884922238531392647850659320044593661876649186009496009612498840169314214423790568681532836440449 * 1152895685055141513788289 := rfl
  have hBridge15 : (q11EdgeS000G034082F01LogP5 * (q11EdgeS000G034082F01LogY ^ 2)) = N3.frac (86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481) (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481 : Int) * 2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 = (86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481 : Int) * 2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 := rfl
  have hBridge19 : (q11EdgeS000G034082F01LogP5 * (q11EdgeS000G034082F01LogY ^ 2)) = q11EdgeS000G034082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01LogY ^ 2) 5 q11EdgeS000G034082F01LogP5 q11EdgeS000G034082F01LogP6 q11EdgeS000G034082F01LogP5_exact hBridge19
def q11EdgeS000G034082F01LogPositive : QI := ⟨((1497840807519 : Rat) / 549755813888), ((46807525235 : Rat) / 17179869184)⟩
theorem q11EdgeS000G034082F01LogPositive_exact : logPos q11EdgeS000G034082F01LogArgument q11EdgeS000G034082F01LogK = q11EdgeS000G034082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082F01LogArgument q11EdgeS000G034082F01LogK q11EdgeS000G034082F01LogDown q11EdgeS000G034082F01LogUp q11EdgeS000G034082F01LogY q11EdgeS000G034082F01LogH0 q11EdgeS000G034082F01LogP6 q11EdgeS000G034082F01LogPositive
    q11EdgeS000G034082F01LogDown_exact q11EdgeS000G034082F01LogUp_exact q11EdgeS000G034082F01LogY_exact q11EdgeS000G034082F01LogH0_exact q11EdgeS000G034082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F01LogDown = N3.frac (523973986879) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082F01LogUp = N3.frac (1047947973759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082F01LogY = N3.frac (-25781827009) (1073729800767) := rfl
  have hBridge7 : q11EdgeS000G034082F01LogH0 = N3.frac (261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276) (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955) := rfl
  have hBridge8 : q11EdgeS000G034082F01LogP6 = N3.frac (86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481) (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523973986879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523973986878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073729800767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073729800766 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25781827009 : Int) * 1 < (0 : Int) * 1073729800767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25781827008 rfl
  have hBridge16 : q11EdgeS000G034082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082F01LogY) = N3.frac (25781827009) (1073729800767) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25781827009) (1073729800767))
  have hInt18 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25781827009 : Int) * (261440598252567413738217392461771299755742627798624319936154080072134117315027989625942867840352522528707683713048563286276 : Int) * (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 : Int) = (-6740416277277160751109250824484448296023640384231206704774194417189296054062963184529105637177318165411916737818904854662756375828484 : Int) * 1073729800767 * 261390345954545997904360143565020611528723140834612739056186607503312204551987900270684488395324184386456314130047343190955 := rfl
  have hBridge22 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0) = N3.frac (-6740416277277160751109250824484448296023640384231206704774194417189296054062963184529105637177318165411916737818904854662756375828484) (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6740416277277160751109250824484448296023640384231206704774194417189296054062963184529105637177318165411916737818904854662756375828484 : Int) * (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 : Int) = (-13480832554554321502218501648968896592047280768462413409548388834378592108125926369058211274354636330823833475637809709325512751656968 : Int) * 1 * 280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) = N3.frac (-13480832554554321502218501648968896592047280768462413409548388834378592108125926369058211274354636330823833475637809709325512751656968) (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2521361339259774191660173620013609841743589963193108836220239494305906316261488611726977266594907739120888326460799059257074544153362924410509284715169850687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25781827009 : Int) * (86251028110760815518002301245661296216226208684371308259440594316586319319388235112185077697773439688250186829219138451252481 : Int) * (2521361339259774191660173620013609841743589963193108836220239494305906316261488611726977266594907739120888326460799059257074544153362924410509284715169850687 : Int) = (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329 : Int) * 1073729800767 * 2348227028307013608962603237741276397838665710918009573680572292296355533831867120832387426442356897461168150598114244149990918469730364142101761 := rfl
  have hBridge32 : ((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) = N3.frac (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329) (2521361339259774191660173620013609841743589963193108836220239494305906316261488611726977266594907739120888326460799059257074544153362924410509284715169850687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073729800767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25781827009 : Int) * (-25781827009 : Int) * (1152895685055141513788289 : Int) = (664702603922001886081 : Int) * 1073729800767 * 1073729800767 := rfl
  have hBridge37 : (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) = N3.frac (664702603922001886081) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082F01LogY ^ 2) = (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogY) := pow_two q11EdgeS000G034082F01LogY
  have hBridge39 : (q11EdgeS000G034082F01LogY ^ 2) = N3.frac (664702603922001886081) (1152895685055141513788289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1152895685055141513788289 - (664702603922001886081 : Int) * 1) * (1152895685055141513788289 : Int) = (1152230982451219511902208 : Int) * 1 * 1152895685055141513788289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2)) = N3.frac (1152230982451219511902208) (1152895685055141513788289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2521361339259774191660173620013609841743589963193108836220239494305906316261488611726977266594907739120888326460799059257074544153362924410509284715169850687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1152895685055141513788289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2519907647074644641868331249488712599569085004864337181617329707175409276845999745872008012291964372975429903458249638856028192436498176752014340882551537664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152230982451219511902208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329 : Int) * 1152895685055141513788289 * (2519907647074644641868331249488712599569085004864337181617329707175409276845999745872008012291964372975429903458249638856028192436498176752014340882551537664 : Int) = (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329 : Int) * 2521361339259774191660173620013609841743589963193108836220239494305906316261488611726977266594907739120888326460799059257074544153362924410509284715169850687 * (1152230982451219511902208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))) = N3.frac (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329) (2519907647074644641868331249488712599569085004864337181617329707175409276845999745872008012291964372975429903458249638856028192436498176752014340882551537664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2519907647074644641868331249488712599569085004864337181617329707175409276845999745872008012291964372975429903458249638856028192436498176752014340882551537664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329 : Int) * (1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 : Int) = (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329 : Int) * 1 * 2519907647074644641868331249488712599569085004864337181617329707175409276845999745872008012291964372975429903458249638856028192436498176752014340882551537664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2)))) = N3.frac (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329) (1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G034082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G034082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G034082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047947973759 : Int) * 549755813888 - (523973986879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G034082F01LogUp - q11EdgeS000G034082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047947973758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523973986879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1047947973758 : Int) = (1 : Int) * 1099511627776 * (523973986879 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082F01LogUp - q11EdgeS000G034082F01LogDown) / q11EdgeS000G034082F01LogDown) = N3.frac (1) (1047947973758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13480832554554321502218501648968896592047280768462413409548388834378592108125926369058211274354636330823833475637809709325512751656968 : Int) * 1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 - (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329 : Int) * 280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485) * (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) = (-3328507058270251954867947445901333307063723854606281819879157427106128349461746659000255947776605065721672296929038175891576761664366634041475158166589931383 : Int) * 280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 * 1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) = N3.frac (-3328507058270251954867947445901333307063723854606281819879157427106128349461746659000255947776605065721672296929038175891576761664366634041475158166589931383) (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3328507058270251954867947445901333307063723854606281819879157427106128349461746659000255947776605065721672296929038175891576761664366634041475158166589931383 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760) * (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 : Int) = (18005833609987799602733636835992567911992735252020897275134069447993776710197406399096931747080591389886181943633629235216545794844740975589263800304056834966027481528180793 : Int) * 69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) + ((q11EdgeS000G034082F01LogK : Rat) * L2.lo)) = N3.frac (18005833609987799602733636835992567911992735252020897275134069447993776710197406399096931747080591389886181943633629235216545794844740975589263800304056834966027481528180793) (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13480832554554321502218501648968896592047280768462413409548388834378592108125926369058211274354636330823833475637809709325512751656968 : Int) * 1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 + (2223709086100031437060898055979544750853450371112394551467910293782377064108502097372175381195218806517361206742858054102211644524059329 : Int) * 280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485) * (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) = (-3328507058270251954623339446430329848987025068448531897285277886283764948800276526684194470724669835010733004997564107174667028922652248090231877268943405193 : Int) * 280662604084191878767785816470685098326984401306251218404399405693305040686205518651436721095428760035646510304004900732701786186462485 * 1259953823537322320934165624744356299784542502432168590808664853587704638422999872936004006145982186487714951729124819428014096218249088376007170441275768832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) = N3.frac (-3328507058270251954623339446430329848987025068448531897285277886283764948800276526684194470724669835010733004997564107174667028922652248090231877268943405193) (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047947973758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3328507058270251954623339446430329848987025068448531897285277886283764948800276526684194470724669835010733004997564107174667028922652248090231877268943405193 : Int) * 1047947973758 + (1 : Int) * 69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760) * (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) = (-3328507058204125141050669266778868169805809033338372775845507079605435417373099492303438241187245081245155506330541466389904803561974911803604717625191694473 : Int) * 69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 * 1047947973758 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) + ((q11EdgeS000G034082F01LogUp - q11EdgeS000G034082F01LogDown) / q11EdgeS000G034082F01LogDown)) = N3.frac (-3328507058204125141050669266778868169805809033338372775845507079605435417373099492303438241187245081245155506330541466389904803561974911803604717625191694473) (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3328507058204125141050669266778868169805809033338372775845507079605435417373099492303438241187245081245155506330541466389904803561974911803604717625191694473 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760) * (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 : Int) = (18005833609994105947156403332679567809745824323171836017770392394354915056112872081554484917002697174924408802912366569518396041987799674483004792059486392418488874645807047 : Int) * 69297460294552727651379109360939596488149837633769272494476566947323755113264993011480220338029020256824322345101865068540775292003699860680394374270167285760 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) + ((q11EdgeS000G034082F01LogUp - q11EdgeS000G034082F01LogDown) / q11EdgeS000G034082F01LogDown)) + ((q11EdgeS000G034082F01LogK : Rat) * L2.hi)) = N3.frac (18005833609994105947156403332679567809745824323171836017770392394354915056112872081554484917002697174924408802912366569518396041987799674483004792059486392418488874645807047) (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995681615038 : Int) * 6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 ≤ (18005833609987799602733636835992567911992735252020897275134069447993776710197406399096931747080591389886181943633629235216545794844740975589263800304056834966027481528180793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5654887925504286113649491541507622312962330020299195406655547612314317473123792879713274730349195608450761612779109480856674444582763837147714649679181875399835727448506368 rfl
  have hInt115 : (18005833609987799602733636835992567911992735252020897275134069447993776710197406399096931747080591389886181943633629235216545794844740975589263800304056834966027481528180793 : Int) * 1099511627776 < ((2995681615038 : Int)+1) * 6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953832882005396317703038876977980684641070938121488692015084458925512077930684145459933538582099810939375329617232326369580523297838032500302697110194124600164272551493631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) + ((q11EdgeS000G034082F01LogK : Rat) * L2.lo))) = N3.frac (2995681615038) 1099511627776 := root129_rdn_cert (2995681615038 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995681615040 : Int)-1) * 6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 < (18005833609994105947156403332679567809745824323171836017770392394354915056112872081554484917002697174924408802912366569518396041987799674483004792059486392418488874645807047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5980066139586693567777129879466548868843467768404687644740474206920321334040329741663321294465060619389200414553213438482783036875970270648645703548943959957721700181737471 rfl
  have hInt119 : (18005833609994105947156403332679567809745824323171836017770392394354915056112872081554484917002697174924408802912366569518396041987799674483004792059486392418488874645807047 : Int) * 1099511627776 ≤ (2995681615040 : Int) * 6608720807509682431352530418485602997603400958420684098670632071239829551054477025173208268931295419390136942396341807226254967880601869648017346789376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628654667922988863575400539019054128759933190015996453930157864319508217014147283509886974466234800000936527843128368743471931004631598999371643240432040042278299818262528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) + ((q11EdgeS000G034082F01LogUp - q11EdgeS000G034082F01LogDown) / q11EdgeS000G034082F01LogDown)) + ((q11EdgeS000G034082F01LogK : Rat) * L2.hi))) = N3.frac (2995681615040) 1099511627776 := root129_rup_cert (2995681615040 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082F01LogPositive.lo = N3.frac (1497840807519) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G034082F01LogPositive.hi = N3.frac (46807525235) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995681615038 : Int) * 549755813888 = (1497840807519 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) + ((q11EdgeS000G034082F01LogK : Rat) * L2.lo))) = q11EdgeS000G034082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995681615040 : Int) * 17179869184 = (46807525235 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082F01LogY * q11EdgeS000G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F01LogY) * q11EdgeS000G034082F01LogP6) / ((1 : Rat) - (q11EdgeS000G034082F01LogY ^ 2))))) + ((q11EdgeS000G034082F01LogUp - q11EdgeS000G034082F01LogDown) / q11EdgeS000G034082F01LogDown)) + ((q11EdgeS000G034082F01LogK : Rat) * L2.hi))) = q11EdgeS000G034082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082F01LogValue : QI := ⟨((1497840807519 : Rat) / 549755813888), ((46807525235 : Rat) / 17179869184)⟩
theorem q11EdgeS000G034082F01LogValue_exact : logI q11EdgeS000G034082F01LogArgument = q11EdgeS000G034082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082F01LogArgument q11EdgeS000G034082F01LogK q11EdgeS000G034082F01LogPositive q11EdgeS000G034082F01LogValue q11EdgeS000G034082F01LogK_exact q11EdgeS000G034082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F01LogArgument = N3.frac (23860973349039009417742601357914628283432041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (23860973349039009417742601357914628283432041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23860973349039009417742601357914628283432040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F01LogPositive.lo = N3.frac (1497840807519) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G034082F01LogPositive.hi = N3.frac (46807525235) (17179869184) := rfl
  have hBridge11 : q11EdgeS000G034082F01LogValue.lo = N3.frac (1497840807519) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G034082F01LogValue.hi = N3.frac (46807525235) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497840807519 : Int) * 549755813888 = (1497840807519 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G034082F01LogPositive.lo = q11EdgeS000G034082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46807525235 : Int) * 17179869184 = (46807525235 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS000G034082F01LogPositive.hi = q11EdgeS000G034082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082F01AtanMagnitude : Rat := ((4884181953052127699821 : Rat) / 75762777925000000000)
def q11EdgeS000G034082F01AtanReduced : Rat := ((75762777925000000000 : Rat) / 4884181953052127699821)
def q11EdgeS000G034082F01AtanRatio : Rat := ((75762777925000000000 : Rat) / 4884181953052127699821)
def q11EdgeS000G034082F01AtanDown : Rat := ((8527738737 : Rat) / 549755813888)
def q11EdgeS000G034082F01AtanUp : Rat := ((17055477475 : Rat) / 1099511627776)
def q11EdgeS000G034082F01AtanIndex : Nat := 0
theorem q11EdgeS000G034082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082F01AtanArgument = q11EdgeS000G034082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082F01AtanArgument = N3.frac (4884181953052127699821) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (4884181953052127699821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884181953052127699821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082F01AtanMagnitude = N3.frac (4884181953052127699821) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884181953052127699821 : Int) * 75762777925000000000 = (4884181953052127699821 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082F01AtanArgument = q11EdgeS000G034082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082F01AtanMagnitude = q11EdgeS000G034082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G034082F01AtanMagnitude = N3.frac (4884181953052127699821) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (4884181953052127699821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4808419175127127699820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (4884181953052127699821 : Int) = (75762777925000000000 : Int) * 1 * (4884181953052127699821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082F01AtanMagnitude) = N3.frac (75762777925000000000) (4884181953052127699821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082F01AtanReduced = N3.frac (75762777925000000000) (4884181953052127699821) := rfl
  have hInt14 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 4884181953052127699821 = (75762777925000000000 : Int) * 4884181953052127699821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082F01AtanMagnitude) = q11EdgeS000G034082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082F01AtanIndex_exact : atIdx q11EdgeS000G034082F01AtanReduced = q11EdgeS000G034082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G034082F01AtanReduced = N3.frac (75762777925000000000) (4884181953052127699821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4884181953052127699821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4884181953052127699820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 4884181953052127699821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4278079729652127699820 rfl
  have hBridge13 : q11EdgeS000G034082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082F01AtanIndex]
theorem q11EdgeS000G034082F01AtanRatio_exact : (q11EdgeS000G034082F01AtanReduced - (q11EdgeS000G034082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082F01AtanReduced * ((q11EdgeS000G034082F01AtanIndex : Rat) / 4)) = q11EdgeS000G034082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G034082F01AtanReduced = N3.frac (75762777925000000000) (4884181953052127699821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 4884181953052127699821) * (4884181953052127699821 : Int) = (75762777925000000000 : Int) * 4884181953052127699821 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082F01AtanReduced - ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (4884181953052127699821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4884181953052127699821 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082F01AtanReduced * ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082F01AtanReduced * ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (4884181953052127699821 : Int) = (75762777925000000000 : Int) * 4884181953052127699821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F01AtanReduced - ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F01AtanReduced * ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (4884181953052127699821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082F01AtanRatio = N3.frac (75762777925000000000) (4884181953052127699821) := rfl
  have hInt35 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4884181953052127699821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 4884181953052127699821 = (75762777925000000000 : Int) * 4884181953052127699821 := rfl
  have hBridge38 : ((q11EdgeS000G034082F01AtanReduced - ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F01AtanReduced * ((q11EdgeS000G034082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082F01AtanDown_exact : rdn q11EdgeS000G034082F01AtanRatio = q11EdgeS000G034082F01AtanDown := by
  have hBridge1 : q11EdgeS000G034082F01AtanRatio = N3.frac (75762777925000000000) (4884181953052127699821) := rfl
  have hInt2 : 0 < (4884181953052127699821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17055477474 : Int) * 4884181953052127699821 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1950460112731500667846 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((17055477474 : Int)+1) * 4884181953052127699821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2933721840320627031974 rfl
  have hBridge5 : (rdn q11EdgeS000G034082F01AtanRatio) = N3.frac (17055477474) 1099511627776 := root129_rdn_cert (17055477474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17055477474 : Int) * 549755813888 = (8527738737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082F01AtanRatio) = q11EdgeS000G034082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082F01AtanUp_exact : rup q11EdgeS000G034082F01AtanRatio = q11EdgeS000G034082F01AtanUp := by
  have hBridge1 : q11EdgeS000G034082F01AtanRatio = N3.frac (75762777925000000000) (4884181953052127699821) := rfl
  have hInt2 : 0 < (4884181953052127699821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17055477475 : Int)-1) * 4884181953052127699821 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1950460112731500667845 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (17055477475 : Int) * 4884181953052127699821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2933721840320627031975 rfl
  have hBridge5 : (rup q11EdgeS000G034082F01AtanRatio) = N3.frac (17055477475) 1099511627776 := root129_rup_cert (17055477475 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F01AtanUp = N3.frac (17055477475) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17055477475 : Int) * 1099511627776 = (17055477475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082F01AtanRatio) = q11EdgeS000G034082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082F01AtanH0 : Rat := ((138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819 : Rat) / (55 * 2 ^ 390))
def q11EdgeS000G034082F01AtanH1 : Rat := ((458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287 : Rat) / (165 * 2 ^ 312))
def q11EdgeS000G034082F01AtanH2 : Rat := ((303624656086446642902274123943877693019837561843025026707047434252289499 : Rat) / (55 * 2 ^ 234))
def q11EdgeS000G034082F01AtanH3 : Rat := ((1004594370343213704211958631014999785742050630215 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G034082F01AtanH4 : Rat := ((3323891502988531457245463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G034082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F01AtanP1 : Rat := ((72722327966530355169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G034082F01AtanP2 : Rat := ((5288536984871603022233243989113285018561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G034082F01AtanP3 : Rat := ((384594721076958298309377088588551869520691849813090087291809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G034082F01AtanP4 : Rat := ((27968623440354825893653062049808727188389301323555665602943046855088366114510721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G034082F01AtanP5 : Rat := ((2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G034082F01AtanP6 : Rat := ((147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G034082F01AtanH6_exact : hsum (-q11EdgeS000G034082F01AtanDown ^ 2) 6 0 = q11EdgeS000G034082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge8 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (-72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082F01AtanH5_exact : hsum (-q11EdgeS000G034082F01AtanDown ^ 2) 5 1 = q11EdgeS000G034082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge8 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (-72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-72722327966530355169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH6)) = q11EdgeS000G034082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F01AtanDown ^ 2) 5 0 q11EdgeS000G034082F01AtanH6 q11EdgeS000G034082F01AtanH5 q11EdgeS000G034082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b727063869fa0219 : q11EdgeS000G034082F01AtanH4 = N3.frac (3323891502988531457245463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanH4_exact : hsum (-q11EdgeS000G034082F01AtanDown ^ 2) 4 2 = q11EdgeS000G034082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge8 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (-72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F01AtanH4 = N3.frac (3323891502988531457245463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b727063869fa0219
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-72722327966530355169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-72722327966530355169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH5) = N3.frac (-72722327966530355169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-72722327966530355169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323891502988531457245463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH5)) = N3.frac (3323891502988531457245463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323891502988531457245463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323891502988531457245463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH5)) = q11EdgeS000G034082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F01AtanDown ^ 2) 4 1 q11EdgeS000G034082F01AtanH5 q11EdgeS000G034082F01AtanH4 q11EdgeS000G034082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9543a0b45e80fd4 : q11EdgeS000G034082F01AtanH3 = N3.frac (1004594370343213704211958631014999785742050630215) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanH3_exact : hsum (-q11EdgeS000G034082F01AtanDown ^ 2) 3 3 = q11EdgeS000G034082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge8 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (-72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F01AtanH3 = N3.frac (1004594370343213704211958631014999785742050630215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9543a0b45e80fd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F01AtanH4 = N3.frac (3323891502988531457245463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b727063869fa0219
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-72722327966530355169 : Int) * (3323891502988531457245463 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-26857903111721721867813068206398610200427583 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH4) = N3.frac (-26857903111721721867813068206398610200427583) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-26857903111721721867813068206398610200427583 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004594370343213704211958631014999785742050630215 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH4)) = N3.frac (1004594370343213704211958631014999785742050630215) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004594370343213704211958631014999785742050630215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004594370343213704211958631014999785742050630215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH4)) = q11EdgeS000G034082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F01AtanDown ^ 2) 3 2 q11EdgeS000G034082F01AtanH4 q11EdgeS000G034082F01AtanH3 q11EdgeS000G034082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13f4279b2c7e6610 : q11EdgeS000G034082F01AtanH2 = N3.frac (303624656086446642902274123943877693019837561843025026707047434252289499) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanH2_exact : hsum (-q11EdgeS000G034082F01AtanDown ^ 2) 2 4 = q11EdgeS000G034082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge8 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (-72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F01AtanH2 = N3.frac (303624656086446642902274123943877693019837561843025026707047434252289499) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13f4279b2c7e6610
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F01AtanH3 = N3.frac (1004594370343213704211958631014999785742050630215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9543a0b45e80fd4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-72722327966530355169 : Int) * (1004594370343213704211958631014999785742050630215 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-10436634467632748971026799262285377602246586494396344020726318975905 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH3) = N3.frac (-10436634467632748971026799262285377602246586494396344020726318975905) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-10436634467632748971026799262285377602246586494396344020726318975905 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303624656086446642902274123943877693019837561843025026707047434252289499 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH3)) = N3.frac (303624656086446642902274123943877693019837561843025026707047434252289499) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303624656086446642902274123943877693019837561843025026707047434252289499 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303624656086446642902274123943877693019837561843025026707047434252289499 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH3)) = q11EdgeS000G034082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F01AtanDown ^ 2) 2 3 q11EdgeS000G034082F01AtanH3 q11EdgeS000G034082F01AtanH2 q11EdgeS000G034082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd32f7b2e7f18179 : q11EdgeS000G034082F01AtanH1 = N3.frac (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanH1_exact : hsum (-q11EdgeS000G034082F01AtanDown ^ 2) 1 5 = q11EdgeS000G034082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge8 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (-72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F01AtanH1 = N3.frac (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd32f7b2e7f18179
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F01AtanH2 = N3.frac (303624656086446642902274123943877693019837561843025026707047434252289499) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13f4279b2c7e6610
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-72722327966530355169 : Int) * (303624656086446642902274123943877693019837561843025026707047434252289499 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-22080291818643559718490159216587925213068678316791139472199618006724264588139718419879070331 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH2) = N3.frac (-22080291818643559718490159216587925213068678316791139472199618006724264588139718419879070331) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-22080291818643559718490159216587925213068678316791139472199618006724264588139718419879070331 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH2)) = N3.frac (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH2)) = q11EdgeS000G034082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F01AtanDown ^ 2) 1 4 q11EdgeS000G034082F01AtanH2 q11EdgeS000G034082F01AtanH1 q11EdgeS000G034082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_89dd2a4ed5f3ccb1 : q11EdgeS000G034082F01AtanH0 = N3.frac (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanH0_exact : hsum (-q11EdgeS000G034082F01AtanDown ^ 2) 0 6 = q11EdgeS000G034082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge8 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (-72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F01AtanH0 = N3.frac (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_89dd2a4ed5f3ccb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F01AtanH1 = N3.frac (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd32f7b2e7f18179
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-72722327966530355169 : Int) * (458837223873177094835399974207214948346035593690111745124893121576534846416920074013736123654287 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-11122570359252498724809930461261127965860470941730404825977537922066958562853120759647249021227212382024105426486501 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH1) = N3.frac (-11122570359252498724809930461261127965860470941730404825977537922066958562853120759647249021227212382024105426486501) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-11122570359252498724809930461261127965860470941730404825977537922066958562853120759647249021227212382024105426486501 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH1)) = N3.frac (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F01AtanDown ^ 2)) * q11EdgeS000G034082F01AtanH1)) = q11EdgeS000G034082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F01AtanDown ^ 2) 0 5 q11EdgeS000G034082F01AtanH1 q11EdgeS000G034082F01AtanH0 q11EdgeS000G034082F01AtanH1_exact hBridge33
theorem q11EdgeS000G034082F01AtanP0_exact : (q11EdgeS000G034082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_993131e84cb9a747 : q11EdgeS000G034082F01AtanP1 = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanP1_exact : (q11EdgeS000G034082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G034082F01AtanP1 = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_993131e84cb9a747
  have hBridge2 : q11EdgeS000G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge10 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (72722327966530355169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01AtanP0 * (q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72722327966530355169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (72722327966530355169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F01AtanP0 * (q11EdgeS000G034082F01AtanDown ^ 2)) = q11EdgeS000G034082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01AtanDown ^ 2) 0 q11EdgeS000G034082F01AtanP0 q11EdgeS000G034082F01AtanP1 q11EdgeS000G034082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b36e8914c04d9cd1 : q11EdgeS000G034082F01AtanP2 = N3.frac (5288536984871603022233243989113285018561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanP2_exact : (q11EdgeS000G034082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G034082F01AtanP2 = N3.frac (5288536984871603022233243989113285018561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b36e8914c04d9cd1
  have hBridge2 : q11EdgeS000G034082F01AtanP1 = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_993131e84cb9a747
  have hBridge3 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge10 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72722327966530355169 : Int) * (72722327966530355169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5288536984871603022233243989113285018561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01AtanP1 * (q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (5288536984871603022233243989113285018561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5288536984871603022233243989113285018561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5288536984871603022233243989113285018561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F01AtanP1 * (q11EdgeS000G034082F01AtanDown ^ 2)) = q11EdgeS000G034082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01AtanDown ^ 2) 1 q11EdgeS000G034082F01AtanP1 q11EdgeS000G034082F01AtanP2 q11EdgeS000G034082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04406b281cbad3c6 : q11EdgeS000G034082F01AtanP3 = N3.frac (384594721076958298309377088588551869520691849813090087291809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanP3_exact : (q11EdgeS000G034082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G034082F01AtanP3 = N3.frac (384594721076958298309377088588551869520691849813090087291809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04406b281cbad3c6
  have hBridge2 : q11EdgeS000G034082F01AtanP2 = N3.frac (5288536984871603022233243989113285018561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b36e8914c04d9cd1
  have hBridge3 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge10 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5288536984871603022233243989113285018561 : Int) * (72722327966530355169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (384594721076958298309377088588551869520691849813090087291809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01AtanP2 * (q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (384594721076958298309377088588551869520691849813090087291809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384594721076958298309377088588551869520691849813090087291809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (384594721076958298309377088588551869520691849813090087291809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F01AtanP2 * (q11EdgeS000G034082F01AtanDown ^ 2)) = q11EdgeS000G034082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01AtanDown ^ 2) 2 q11EdgeS000G034082F01AtanP2 q11EdgeS000G034082F01AtanP3 q11EdgeS000G034082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_740305dc8a0fdea9 : q11EdgeS000G034082F01AtanP4 = N3.frac (27968623440354825893653062049808727188389301323555665602943046855088366114510721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanP4_exact : (q11EdgeS000G034082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G034082F01AtanP4 = N3.frac (27968623440354825893653062049808727188389301323555665602943046855088366114510721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_740305dc8a0fdea9
  have hBridge2 : q11EdgeS000G034082F01AtanP3 = N3.frac (384594721076958298309377088588551869520691849813090087291809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04406b281cbad3c6
  have hBridge3 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge10 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384594721076958298309377088588551869520691849813090087291809 : Int) * (72722327966530355169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (27968623440354825893653062049808727188389301323555665602943046855088366114510721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01AtanP3 * (q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (27968623440354825893653062049808727188389301323555665602943046855088366114510721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27968623440354825893653062049808727188389301323555665602943046855088366114510721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (27968623440354825893653062049808727188389301323555665602943046855088366114510721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F01AtanP3 * (q11EdgeS000G034082F01AtanDown ^ 2)) = q11EdgeS000G034082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01AtanDown ^ 2) 3 q11EdgeS000G034082F01AtanP3 q11EdgeS000G034082F01AtanP4 q11EdgeS000G034082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16dbaaedb3179a03 : q11EdgeS000G034082F01AtanP5 = N3.frac (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanP5_exact : (q11EdgeS000G034082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G034082F01AtanP5 = N3.frac (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16dbaaedb3179a03
  have hBridge2 : q11EdgeS000G034082F01AtanP4 = N3.frac (27968623440354825893653062049808727188389301323555665602943046855088366114510721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_740305dc8a0fdea9
  have hBridge3 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge10 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27968623440354825893653062049808727188389301323555665602943046855088366114510721 : Int) * (72722327966530355169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01AtanP4 * (q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F01AtanP4 * (q11EdgeS000G034082F01AtanDown ^ 2)) = q11EdgeS000G034082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01AtanDown ^ 2) 4 q11EdgeS000G034082F01AtanP4 q11EdgeS000G034082F01AtanP5 q11EdgeS000G034082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e94b21a2acabd4ab : q11EdgeS000G034082F01AtanP6 = N3.frac (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanP6_exact : (q11EdgeS000G034082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G034082F01AtanP6 = N3.frac (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e94b21a2acabd4ab
  have hBridge2 : q11EdgeS000G034082F01AtanP5 = N3.frac (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16dbaaedb3179a03
  have hBridge3 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8527738737 : Int) * (8527738737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (72722327966530355169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F01AtanDown ^ 2) = (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanDown) := pow_two q11EdgeS000G034082F01AtanDown
  have hBridge10 : (q11EdgeS000G034082F01AtanDown ^ 2) = N3.frac (72722327966530355169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2033943406601872192060473761313132431913861632062886097975895676926797383002735073105718692788266849 : Int) * (72722327966530355169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F01AtanP5 * (q11EdgeS000G034082F01AtanDown ^ 2)) = N3.frac (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F01AtanP5 * (q11EdgeS000G034082F01AtanDown ^ 2)) = q11EdgeS000G034082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F01AtanDown ^ 2) 5 q11EdgeS000G034082F01AtanP5 q11EdgeS000G034082F01AtanP6 q11EdgeS000G034082F01AtanP5_exact hBridge19
def q11EdgeS000G034082F01AtanSeries : QI := ⟨((4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Rat) / (715 * 2 ^ 507)), ((4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS000G034082F01AtanShifted : QI := ⟨((4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Rat) / (715 * 2 ^ 507)), ((4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS000G034082F01AtanPositive : QI := ⟨((8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317 : Rat) / (13637542724609375 * 2 ^ 507)), ((8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS000G034082F01AtanValue : QI := ⟨((1710054716457 : Rat) / 1099511627776), ((1710054716459 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_076d7bd60b8f2b52 : q11EdgeS000G034082F01AtanSeries.lo = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ad88afd47c89bce : q11EdgeS000G034082F01AtanSeries.hi = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanSeries_exact : atser q11EdgeS000G034082F01AtanRatio = q11EdgeS000G034082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082F01AtanRatio q11EdgeS000G034082F01AtanDown q11EdgeS000G034082F01AtanUp q11EdgeS000G034082F01AtanH0 q11EdgeS000G034082F01AtanP6 q11EdgeS000G034082F01AtanSeries
    q11EdgeS000G034082F01AtanDown_exact q11EdgeS000G034082F01AtanUp_exact q11EdgeS000G034082F01AtanH0_exact q11EdgeS000G034082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F01AtanDown = N3.frac (8527738737) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082F01AtanUp = N3.frac (17055477475) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082F01AtanH0 = N3.frac (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_89dd2a4ed5f3ccb1
  have hBridge7 : q11EdgeS000G034082F01AtanP6 = N3.frac (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e94b21a2acabd4ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (8527738737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8527738737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (8527738737 : Int) * (138683939240949314328497411222044259465914821761096641866352015245022873677107328231418569968173675843257306420453505819 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (1182660400864797844452716516682445339775960756674554392444306057282996106307325793065641839578739512632226472219980170680141210603 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanH0) = N3.frac (1182660400864797844452716516682445339775960756674554392444306057282996106307325793065641839578739512632226472219980170680141210603) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8527738737 : Int) * (147913099480263351539781885817687852556332302681268281032820421955191894970418294888096234254244351581883579479918492481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1261364268147576349887246584218407620018979452219460484452985080671975201007671562410707337033745863648275828155119241932866936497 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanP6) = N3.frac (1261364268147576349887246584218407620018979452219460484452985080671975201007671562410707337033745863648275828155119241932866936497) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1261364268147576349887246584218407620018979452219460484452985080671975201007671562410707337033745863648275828155119241932866936497 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1261364268147576349887246584218407620018979452219460484452985080671975201007671562410707337033745863648275828155119241932866936497 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanP6) / (13 : Rat)) = N3.frac (1261364268147576349887246584218407620018979452219460484452985080671975201007671562410707337033745863648275828155119241932866936497) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1182660400864797844452716516682445339775960756674554392444306057282996106307325793065641839578739512632226472219980170680141210603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1261364268147576349887246584218407620018979452219460484452985080671975201007671562410707337033745863648275828155119241932866936497 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanH0) - ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanP6) / (13 : Rat))) = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1182660400864797844452716516682445339775960756674554392444306057282996106307325793065641839578739512632226472219980170680141210603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1261364268147576349887246584218407620018979452219460484452985080671975201007671562410707337033745863648275828155119241932866936497 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (4646683256934035292675902292752166032715273309661749046669893361621728599545511619406466026377252363272944664029260351573806969883944637174685634929055751 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanH0) + ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanP6) / (13 : Rat))) = N3.frac (4646683256934035292675902292752166032715273309661749046669893361621728599545511619406466026377252363272944664029260351573806969883944637174685634929055751) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17055477475 : Int) * 549755813888 - (8527738737 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G034082F01AtanUp - q11EdgeS000G034082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((4646683256934035292675902292752166032715273309661749046669893361621728599545511619406466026377252363272944664029260351573806969883944637174685634929055751 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanH0) + ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F01AtanUp - q11EdgeS000G034082F01AtanDown)) = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082F01AtanSeries.lo = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_076d7bd60b8f2b52
  have hBridge52 : q11EdgeS000G034082F01AtanSeries.hi = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ad88afd47c89bce
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanH0) - ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanP6) / (13 : Rat))) = q11EdgeS000G034082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanH0) + ((q11EdgeS000G034082F01AtanDown * q11EdgeS000G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F01AtanUp - q11EdgeS000G034082F01AtanDown)) = q11EdgeS000G034082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c7cd8f287502635 : q11EdgeS000G034082F01AtanShifted.lo = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b25a88a2db05470b : q11EdgeS000G034082F01AtanShifted.hi = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanShifted_exact : atanS q11EdgeS000G034082F01AtanReduced = q11EdgeS000G034082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082F01AtanReduced q11EdgeS000G034082F01AtanRatio q11EdgeS000G034082F01AtanIndex q11EdgeS000G034082F01AtanSeries q11EdgeS000G034082F01AtanShifted
    q11EdgeS000G034082F01AtanIndex_exact q11EdgeS000G034082F01AtanRatio_exact q11EdgeS000G034082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F01AtanSeries.lo = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_076d7bd60b8f2b52
  have hBridge5 : q11EdgeS000G034082F01AtanSeries.hi = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ad88afd47c89bce
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082F01AtanSeries.lo) = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082F01AtanSeries.hi) = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082F01AtanShifted.lo = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c7cd8f287502635
  have hBridge17 : q11EdgeS000G034082F01AtanShifted.hi = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b25a88a2db05470b
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082F01AtanSeries.lo) = q11EdgeS000G034082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082F01AtanSeries.hi) = q11EdgeS000G034082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_da158a39e85e45a0 : q11EdgeS000G034082F01AtanPositive.lo = N3.frac (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7caadcb8dc95216e : q11EdgeS000G034082F01AtanPositive.hi = N3.frac (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F01AtanPositive_exact : atanP q11EdgeS000G034082F01AtanMagnitude = q11EdgeS000G034082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082F01AtanMagnitude q11EdgeS000G034082F01AtanReduced q11EdgeS000G034082F01AtanShifted q11EdgeS000G034082F01AtanPositive
    q11EdgeS000G034082F01AtanReduced_exact q11EdgeS000G034082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F01AtanMagnitude = N3.frac (4884181953052127699821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (4884181953052127699821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4808419175127127699820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082F01AtanShifted.lo = N3.frac (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c7cd8f287502635
  have hBridge24 : q11EdgeS000G034082F01AtanShifted.hi = N3.frac (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b25a88a2db05470b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (4646683257206502359750601321736277607337113386396398420693996678621764882032345212333240003231014431594526299695675910137259818439882784466029766275979271 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F01AtanShifted.hi) = N3.frac (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (4646683256934035292675763542682669799316785712537485021831691273881984458892221791047592109105141519401079486222186639528805659542847574058073019566041081 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F01AtanShifted.lo) = N3.frac (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082F01AtanPositive.lo = N3.frac (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da158a39e85e45a0
  have hBridge46 : q11EdgeS000G034082F01AtanPositive.hi = N3.frac (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7caadcb8dc95216e
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F01AtanShifted.hi) = q11EdgeS000G034082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F01AtanShifted.lo) = q11EdgeS000G034082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082F01AtanValue_exact : atanI q11EdgeS000G034082F01AtanArgument = q11EdgeS000G034082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082F01AtanArgument q11EdgeS000G034082F01AtanMagnitude q11EdgeS000G034082F01AtanPositive q11EdgeS000G034082F01AtanValue
    q11EdgeS000G034082F01AtanMagnitude_exact q11EdgeS000G034082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F01AtanArgument = N3.frac (4884181953052127699821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (4884181953052127699821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884181953052127699821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F01AtanPositive.lo = N3.frac (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da158a39e85e45a0
  have hBridge10 : q11EdgeS000G034082F01AtanPositive.hi = N3.frac (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7caadcb8dc95216e
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1710054716457 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5609372116797581118494930168510563603171998196573093694845833161843459847366364794496694938601782457348951867863357854574187341507349374016383643490841678447639099604992 rfl
  have hInt13 : (8886978018389936907844274599710593007286748691888807052610076294970975230924933408392655355317948931955153201995251482556796006468135430078576997077954136206811782975317 : Int) * 1099511627776 < ((1710054716457 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104676429700811061825945400902848002870235843760869499686767737054820583369334196571513352445633246661995346861264827973640633176019903408249894659558321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS000G034082F01AtanPositive.lo) = N3.frac (1710054716457) 1099511627776 := root129_rdn_cert (1710054716457 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1710054716459 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5609372148213805011110041872908792272611899040972881475377397755825805337824101935274787037590313386700370405065451655346127628976523386440856417775580431907781601132543 rfl
  have hInt17 : (8886978018395133804751561078158066196216084539345304679313656022239367543371674084344163662190519961399047229852494505721939971341521940906629032663459342235963759259819 : Int) * 1099511627776 ≤ (1710054716459 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104676398284587169210833696504619333430334999361081719155203143072475092911597055793421253457102317310576809659171027201700345706845890983777120374819568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS000G034082F01AtanPositive.hi) = N3.frac (1710054716459) 1099511627776 := root129_rup_cert (1710054716459 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082F01AtanValue.lo = N3.frac (1710054716457) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G034082F01AtanValue.hi = N3.frac (1710054716459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710054716457 : Int) * 1099511627776 = (1710054716457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082F01AtanPositive.lo) = q11EdgeS000G034082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710054716459 : Int) * 1099511627776 = (1710054716459 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082F01AtanPositive.hi) = q11EdgeS000G034082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082F01 : EV := ⟨⟨((414723615005 : Rat) / 274877906944), ((1658894460025 : Rat) / 1099511627776)⟩, ⟨((1497840807519 : Rat) / 1099511627776), ((46807525235 : Rat) / 34359738368)⟩, ⟨((1710054716457 : Rat) / 1099511627776), ((1710054716459 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G034082F01AtU_exact : edge q11EdgeS000G034082F01U q11EdgeS000G034082Y = q11EdgeS000G034082F01 := by
  refine q11Edge082_exact q11EdgeS000G034082F01U q11EdgeS000G034082Y q11EdgeS000G034082F01LogArgument q11EdgeS000G034082F01AtanArgument q11EdgeS000G034082F01LogValue q11EdgeS000G034082F01AtanValue q11EdgeS000G034082F01
    q11EdgeS000G034082F01LogArgument_exact q11EdgeS000G034082F01AtanArgument_exact q11EdgeS000G034082F01LogValue_exact q11EdgeS000G034082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F01U = N3.frac (4884181953052127699821) (1250875650505354645000) := rfl
  have hBridge5 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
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
  have hInt17 : 0 < (1250875650505354645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250875650505354644999 rfl
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (4884181953052127699821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884181953052127699821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082F01LogValue.lo = N3.frac (1497840807519) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G034082F01LogValue.hi = N3.frac (46807525235) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497840807519 : Int) * (1099511627776 : Int) = (1497840807519 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.lo) = N3.frac (1497840807519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46807525235 : Int) * (34359738368 : Int) = (46807525235 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.hi) = N3.frac (46807525235) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082F01AtanValue.lo = N3.frac (1710054716457) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G034082F01AtanValue.hi = N3.frac (1710054716459) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497840807519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398329179743 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.lo) - (1 : Rat)) = N3.frac (398329179743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4884181953052127699821 : Int) * (398329179743 : Int) * (1375352322632505362728112619520000 : Int) = (1945512191074817761990588257926003 : Int) * 1250875650505354645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.lo) - (1 : Rat))) = N3.frac (1945512191074817761990588257926003) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (1710054716457 : Int) * (4297976008226579258525351936 : Int) = (404870299132907918161640625 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.lo) = N3.frac (404870299132907918161640625) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1945512191074817761990588257926003 : Int) * 4297976008226579258525351936 + (404870299132907918161640625 : Int) * 1375352322632505362728112619520000) * (1375352322632505362728112619520000 : Int) = (2075070686797348295802313257926003 : Int) * 1375352322632505362728112619520000 * 4297976008226579258525351936 := rfl
  have hBridge57 : ((q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.lo)) = N3.frac (2075070686797348295802313257926003) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46807525235 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (12447786867 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.hi) - (1 : Rat)) = N3.frac (12447786867) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42979760082265792585253519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4884181953052127699821 : Int) * (12447786867 : Int) * (42979760082265792585253519360000 : Int) = (60797255971240685748238762050807 : Int) * 1250875650505354645000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.hi) - (1 : Rat))) = N3.frac (60797255971240685748238762050807) (42979760082265792585253519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (1710054716459 : Int) * (4297976008226579258525351936 : Int) = (404870299133381435523671875 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.hi) = N3.frac (404870299133381435523671875) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42979760082265792585253519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42979760082265792585253519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((60797255971240685748238762050807 : Int) * 4297976008226579258525351936 + (404870299133381435523671875 : Int) * 42979760082265792585253519360000) * (42979760082265792585253519360000 : Int) = (64845958962574500103475480800807 : Int) * 42979760082265792585253519360000 * 4297976008226579258525351936 := rfl
  have hBridge77 : ((q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.hi)) = N3.frac (64845958962574500103475480800807) (42979760082265792585253519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375352322632505362728112619520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1658894460020 : Int) * 1375352322632505362728112619520000 ≤ (2075070686797348295802313257926003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111888355414380096107180697059328 rfl
  have hInt80 : (2075070686797348295802313257926003 : Int) * 1099511627776 < ((1658894460020 : Int)+1) * 1375352322632505362728112619520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263463967218125266620931922460671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.lo))) = N3.frac (1658894460020) 1099511627776 := root129_rdn_cert (1658894460020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42979760082265792585253519360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1658894460025 : Int)-1) * 42979760082265792585253519360000 < (64845958962574500103475480800807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4603063281286346346710519775231 rfl
  have hInt84 : (64845958962574500103475480800807 : Int) * 1099511627776 ≤ (1658894460025 : Int) * 42979760082265792585253519360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38376696800979446238542999584768 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.hi))) = N3.frac (1658894460025) 1099511627776 := root129_rup_cert (1658894460025 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082F01.g.lo = N3.frac (414723615005) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1658894460020 : Int) * 274877906944 = (414723615005 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.lo))) = q11EdgeS000G034082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082F01.g.hi = N3.frac (1658894460025) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1658894460025 : Int) * 1099511627776 = (1658894460025 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F01AtanValue.hi))) = q11EdgeS000G034082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082F01.l.lo = N3.frac (1497840807519) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497840807519 : Int) * 1099511627776 = (1497840807519 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.lo) = q11EdgeS000G034082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082F01.l.hi = N3.frac (46807525235) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46807525235 : Int) * 34359738368 = (46807525235 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F01LogValue.hi) = q11EdgeS000G034082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082F01.a.lo = N3.frac (1710054716457) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1710054716457 : Int) * 1099511627776 = (1710054716457 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G034082F01AtanValue.lo = q11EdgeS000G034082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082F01.a.hi = N3.frac (1710054716459) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1710054716459 : Int) * 1099511627776 = (1710054716459 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G034082F01AtanValue.hi = q11EdgeS000G034082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082F01_exact : edge (q11EdgeS000G034082X + frequencyEdge 1) q11EdgeS000G034082Y = q11EdgeS000G034082F01 := by
  rw [q11EdgeS000G034082F01U_exact]
  exact q11EdgeS000G034082F01AtU_exact

end Li2Lean.P0.Q11Data
end
