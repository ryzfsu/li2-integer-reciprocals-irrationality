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
def q11EdgeS000G034082F00U : Rat := ((3633306302546773054821 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082F00LogArgument : Rat := ((13206654686645016043294447337362288271342041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082F00AtanArgument : Rat := ((3633306302546773054821 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082F00U_exact : q11EdgeS000G034082X + frequencyEdge 0 = q11EdgeS000G034082F00U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 2 + (1 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (3633306302546773054821 : Int) * 1250875650505354645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G034082X + frequencyEdge 0) = N3.frac (3633306302546773054821) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082F00U = N3.frac (3633306302546773054821) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633306302546773054821 : Int) * 1250875650505354645000 = (3633306302546773054821 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X + frequencyEdge 0) = q11EdgeS000G034082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082F00LogArgument_exact : q11EdgeS000G034082F00U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082F00LogArgument := by
  have hBridge1 : q11EdgeS000G034082F00U = N3.frac (3633306302546773054821) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633306302546773054821 : Int) * (3633306302546773054821 : Int) * (1564689893027194140345171817223076025000000 : Int) = (13200914688126103175988822337362288271342041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082F00U * q11EdgeS000G034082F00U) = N3.frac (13200914688126103175988822337362288271342041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00U ^ 2) = (q11EdgeS000G034082F00U * q11EdgeS000G034082F00U) := pow_two q11EdgeS000G034082F00U
  have hBridge8 : (q11EdgeS000G034082F00U ^ 2) = N3.frac (13200914688126103175988822337362288271342041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13200914688126103175988822337362288271342041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (13206654686645016043294447337362288271342041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082F00U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (13206654686645016043294447337362288271342041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082F00LogArgument = N3.frac (13206654686645016043294447337362288271342041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13206654686645016043294447337362288271342041 : Int) * 1564689893027194140345171817223076025000000 = (13206654686645016043294447337362288271342041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082F00U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082F00AtanArgument_exact : q11EdgeS000G034082F00U / q11EdgeS000G034082Y = q11EdgeS000G034082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G034082F00U = N3.frac (3633306302546773054821) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633306302546773054821 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (3633306302546773054821 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082F00U / q11EdgeS000G034082Y) = N3.frac (3633306302546773054821) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082F00AtanArgument = N3.frac (3633306302546773054821) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633306302546773054821 : Int) * 75762777925000000000 = (3633306302546773054821 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082F00U / q11EdgeS000G034082Y) = q11EdgeS000G034082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082F00LogK : Int := 3
def q11EdgeS000G034082F00LogDown : Rat := ((1160043793397 : Rat) / 1099511627776)
def q11EdgeS000G034082F00LogUp : Rat := ((580021896699 : Rat) / 549755813888)
def q11EdgeS000G034082F00LogY : Rat := ((60532165621 : Rat) / 2259555421173)
theorem q11EdgeS000G034082F00LogK_exact : logRed q11EdgeS000G034082F00LogArgument = q11EdgeS000G034082F00LogK := by
  have hBridge1 : q11EdgeS000G034082F00LogArgument = N3.frac (13206654686645016043294447337362288271342041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (485731626128074761875610845491262711515561 : Int) * 13206654686645016043294447337362288271342041 + (-4099783532342758727660309274403064415507141 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082F00LogArgument.num = (13206654686645016043294447337362288271342041 : Int) ∧ q11EdgeS000G034082F00LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (485731626128074761875610845491262711515561) (-4099783532342758727660309274403064415507141) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13206654686645016043294447337362288271342041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13206654686645016043294447337362288271342041 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13206654686645016043294447337362288271342041 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12517519144217553122761374537784608200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13206654686645016043294447337362288271342041 : Int) * 1 * (12517519144217553122761374537784608200000000 : Int) = (13206654686645016043294447337362288271342041 : Int) * 1564689893027194140345171817223076025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082F00LogArgument / pow2z (3 : Int)) = N3.frac (13206654686645016043294447337362288271342041) (12517519144217553122761374537784608200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12517519144217553122761374537784608200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12517519144217553122761374537784608199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13206654686645016043294447337362288271342041 : Int) * 3 ≤ (4 : Int) * 12517519144217553122761374537784608200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10450112516935164361162156139051567985973877 rfl
  have hBridge42 : (q11EdgeS000G034082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12517519144217553122761374537784608200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12517519144217553122761374537784608199999999 rfl
  have hInt45 : (2 : Int) * 12517519144217553122761374537784608200000000 ≤ (13206654686645016043294447337362288271342041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14584925771499941884360592936517648414026123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G034082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13206654686645016043294447337362288271342041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G034082F00LogDown_exact : rdn (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK) = q11EdgeS000G034082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogArgument = N3.frac (13206654686645016043294447337362288271342041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12517519144217553122761374537784608200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13206654686645016043294447337362288271342041 : Int) * 1 * (12517519144217553122761374537784608200000000 : Int) = (13206654686645016043294447337362288271342041 : Int) * 1564689893027194140345171817223076025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK) = N3.frac (13206654686645016043294447337362288271342041) (12517519144217553122761374537784608200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12517519144217553122761374537784608200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160043793397 : Int) * 12517519144217553122761374537784608200000000 ≤ (13206654686645016043294447337362288271342041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10901356078844539123974194612048616572130816 rfl
  have hInt18 : (13206654686645016043294447337362288271342041 : Int) * 1099511627776 < ((1160043793397 : Int)+1) * 12517519144217553122761374537784608200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616163065373013998787179925735991627869183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK)) = N3.frac (1160043793397) 1099511627776 := root129_rdn_cert (1160043793397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F00LogDown = N3.frac (1160043793397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160043793397 : Int) * 1099511627776 = (1160043793397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK)) = q11EdgeS000G034082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F00LogUp_exact : rup (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK) = q11EdgeS000G034082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogArgument = N3.frac (13206654686645016043294447337362288271342041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12517519144217553122761374537784608200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13206654686645016043294447337362288271342041 : Int) * 1 * (12517519144217553122761374537784608200000000 : Int) = (13206654686645016043294447337362288271342041 : Int) * 1564689893027194140345171817223076025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK) = N3.frac (13206654686645016043294447337362288271342041) (12517519144217553122761374537784608200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12517519144217553122761374537784608200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160043793398 : Int)-1) * 12517519144217553122761374537784608200000000 < (13206654686645016043294447337362288271342041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10901356078844539123974194612048616572130815 rfl
  have hInt18 : (13206654686645016043294447337362288271342041 : Int) * 1099511627776 ≤ (1160043793398 : Int) * 12517519144217553122761374537784608200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1616163065373013998787179925735991627869184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK)) = N3.frac (1160043793398) 1099511627776 := root129_rup_cert (1160043793398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F00LogUp = N3.frac (580021896699) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160043793398 : Int) * 549755813888 = (580021896699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082F00LogArgument / pow2z q11EdgeS000G034082F00LogK)) = q11EdgeS000G034082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F00LogY_exact : logCoordinate q11EdgeS000G034082F00LogDown = q11EdgeS000G034082F00LogY := by
  have hBridge1 : q11EdgeS000G034082F00LogDown = N3.frac (1160043793397) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160043793397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60532165621 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082F00LogDown - (1 : Rat)) = N3.frac (60532165621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160043793397 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259555421173 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082F00LogDown + (1 : Rat)) = N3.frac (2259555421173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60532165621 : Int) * 1099511627776 * (2259555421173 : Int) = (60532165621 : Int) * 1099511627776 * (2259555421173 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082F00LogDown - (1 : Rat)) / (q11EdgeS000G034082F00LogDown + (1 : Rat))) = N3.frac (60532165621) (2259555421173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082F00LogDown = ((q11EdgeS000G034082F00LogDown - (1 : Rat)) / (q11EdgeS000G034082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082F00LogDown = N3.frac (60532165621) (2259555421173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt23 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60532165621 : Int) * 2259555421173 = (60532165621 : Int) * 2259555421173 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082F00LogDown = q11EdgeS000G034082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082F00LogH0 : Rat := ((148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692 : Rat) / 148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985)
def q11EdgeS000G034082F00LogH1 : Rat := ((9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427 : Rat) / 29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465)
def q11EdgeS000G034082F00LogH2 : Rat := ((1139223408364506316164268806134750450660309159937116272473093152479441719392 : Rat) / 5693196946067773515287934208516211152404859413048705904150326782625869031585)
def q11EdgeS000G034082F00LogH3 : Rat := ((31877529836280383649146404434033863380610364928015 : Rat) / 223018149283288362300191057799188967652625097591573)
def q11EdgeS000G034082F00LogH4 : Rat := ((693758950648742483364148 : Rat) / 6240166412763914175961691)
def q11EdgeS000G034082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F00LogP1 : Rat := ((3664143074768174315641 : Rat) / 5105590701352293416695929)
def q11EdgeS000G034082F00LogP2 : Rat := ((13425944472371570673151411820078518697240881 : Rat) / 26067056409735003385736617145359749465891245173041)
def q11EdgeS000G034082F00LogP3 : Rat := ((49194581460662340743427361507974789888336451348946230637102919721 : Rat) / 133087720817168731526211449030249091874399310954385332824293353360085250089)
def q11EdgeS000G034082F00LogP4 : Rat := ((180255984975204733234447097454703486731136081578332908510278532727043245133562137656161 : Rat) / 679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681)
def q11EdgeS000G034082F00LogP5 : Rat := ((660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201 : Rat) / 3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649)
def q11EdgeS000G034082F00LogP6 : Rat := ((2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841 : Rat) / 17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921)
theorem q11EdgeS000G034082F00LogH6_exact : hsum (q11EdgeS000G034082F00LogY ^ 2) 6 0 = q11EdgeS000G034082F00LogH6 := by
  have hBridge1 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt2 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge6 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge8 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082F00LogH5_exact : hsum (q11EdgeS000G034082F00LogY ^ 2) 5 1 = q11EdgeS000G034082F00LogH5 := by
  have hBridge1 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt2 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge6 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge8 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3664143074768174315641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5105590701352293416695929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH6)) = q11EdgeS000G034082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 5 0 q11EdgeS000G034082F00LogH6 q11EdgeS000G034082F00LogH5 q11EdgeS000G034082F00LogH6_exact hBridge32
theorem q11EdgeS000G034082F00LogH4_exact : hsum (q11EdgeS000G034082F00LogY ^ 2) 4 2 = q11EdgeS000G034082F00LogH4 := by
  have hBridge1 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt2 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge6 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge8 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogH4 = N3.frac (693758950648742483364148) (6240166412763914175961691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56161497714875227583655219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3664143074768174315641 : Int) * (1 : Int) * (56161497714875227583655219 : Int) = (3664143074768174315641 : Int) * 5105590701352293416695929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH5) = N3.frac (3664143074768174315641) (56161497714875227583655219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56161497714875227583655219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6240166412763914175961691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56161497714875227583655219 + (3664143074768174315641 : Int) * 9) * (6240166412763914175961691 : Int) = (693758950648742483364148 : Int) * 9 * 56161497714875227583655219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH5)) = N3.frac (693758950648742483364148) (6240166412763914175961691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6240166412763914175961691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6240166412763914175961691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (693758950648742483364148 : Int) * 6240166412763914175961691 = (693758950648742483364148 : Int) * 6240166412763914175961691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH5)) = q11EdgeS000G034082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 4 1 q11EdgeS000G034082F00LogH5 q11EdgeS000G034082F00LogH4 q11EdgeS000G034082F00LogH5_exact hBridge32
theorem q11EdgeS000G034082F00LogH3_exact : hsum (q11EdgeS000G034082F00LogY ^ 2) 3 3 = q11EdgeS000G034082F00LogH3 := by
  have hBridge1 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt2 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge6 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge8 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogH3 = N3.frac (31877529836280383649146404434033863380610364928015) (223018149283288362300191057799188967652625097591573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F00LogH4 = N3.frac (693758950648742483364148) (6240166412763914175961691) := rfl
  have hInt19 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6240166412763914175961691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31859735611898337471455865399884138236089299655939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3664143074768174315641 : Int) * (693758950648742483364148 : Int) * (31859735611898337471455865399884138236089299655939 : Int) = (2542032054578025384362719164246449217295038868 : Int) * 5105590701352293416695929 * 6240166412763914175961691 := rfl
  have hBridge23 : ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH4) = N3.frac (2542032054578025384362719164246449217295038868) (31859735611898337471455865399884138236089299655939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31859735611898337471455865399884138236089299655939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (223018149283288362300191057799188967652625097591573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31859735611898337471455865399884138236089299655939 + (2542032054578025384362719164246449217295038868 : Int) * 7) * (223018149283288362300191057799188967652625097591573 : Int) = (31877529836280383649146404434033863380610364928015 : Int) * 7 * 31859735611898337471455865399884138236089299655939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH4)) = N3.frac (31877529836280383649146404434033863380610364928015) (223018149283288362300191057799188967652625097591573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (223018149283288362300191057799188967652625097591573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (223018149283288362300191057799188967652625097591573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31877529836280383649146404434033863380610364928015 : Int) * 223018149283288362300191057799188967652625097591573 = (31877529836280383649146404434033863380610364928015 : Int) * 223018149283288362300191057799188967652625097591573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH4)) = q11EdgeS000G034082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 3 2 q11EdgeS000G034082F00LogH4 q11EdgeS000G034082F00LogH3 q11EdgeS000G034082F00LogH4_exact hBridge32
theorem q11EdgeS000G034082F00LogH2_exact : hsum (q11EdgeS000G034082F00LogY ^ 2) 2 4 = q11EdgeS000G034082F00LogH2 := by
  have hBridge1 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt2 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge6 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge8 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogH2 = N3.frac (1139223408364506316164268806134750450660309159937116272473093152479441719392) (5693196946067773515287934208516211152404859413048705904150326782625869031585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F00LogH3 = N3.frac (31877529836280383649146404434033863380610364928015) (223018149283288362300191057799188967652625097591573) := rfl
  have hInt19 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (223018149283288362300191057799188967652625097591573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1138639389213554703057586841703242230480971882609741180830065356525173806317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3664143074768174315641 : Int) * (31877529836280383649146404434033863380610364928015 : Int) * (1138639389213554703057586841703242230480971882609741180830065356525173806317 : Int) = (116803830190322621336392886301644035867455465475018328605559190853582615 : Int) * 5105590701352293416695929 * 223018149283288362300191057799188967652625097591573 := rfl
  have hBridge23 : ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH3) = N3.frac (116803830190322621336392886301644035867455465475018328605559190853582615) (1138639389213554703057586841703242230480971882609741180830065356525173806317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1138639389213554703057586841703242230480971882609741180830065356525173806317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5693196946067773515287934208516211152404859413048705904150326782625869031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1138639389213554703057586841703242230480971882609741180830065356525173806317 + (116803830190322621336392886301644035867455465475018328605559190853582615 : Int) * 5) * (5693196946067773515287934208516211152404859413048705904150326782625869031585 : Int) = (1139223408364506316164268806134750450660309159937116272473093152479441719392 : Int) * 5 * 1138639389213554703057586841703242230480971882609741180830065356525173806317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH3)) = N3.frac (1139223408364506316164268806134750450660309159937116272473093152479441719392) (5693196946067773515287934208516211152404859413048705904150326782625869031585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5693196946067773515287934208516211152404859413048705904150326782625869031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5693196946067773515287934208516211152404859413048705904150326782625869031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1139223408364506316164268806134750450660309159937116272473093152479441719392 : Int) * 5693196946067773515287934208516211152404859413048705904150326782625869031585 = (1139223408364506316164268806134750450660309159937116272473093152479441719392 : Int) * 5693196946067773515287934208516211152404859413048705904150326782625869031585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH3)) = q11EdgeS000G034082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 2 3 q11EdgeS000G034082F00LogH3 q11EdgeS000G034082F00LogH2 q11EdgeS000G034082F00LogH3_exact hBridge32
theorem q11EdgeS000G034082F00LogH1_exact : hsum (q11EdgeS000G034082F00LogY ^ 2) 1 5 = q11EdgeS000G034082F00LogH1 := by
  have hBridge1 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt2 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge6 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge8 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogH1 = N3.frac (9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427) (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F00LogH2 = N3.frac (1139223408364506316164268806134750450660309159937116272473093152479441719392) (5693196946067773515287934208516211152404859413048705904150326782625869031585) := rfl
  have hInt19 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5693196946067773515287934208516211152404859413048705904150326782625869031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3664143074768174315641 : Int) * (1139223408364506316164268806134750450660309159937116272473093152479441719392 : Int) * (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) = (4174277562372601647885171906767203740795076564946642190811159033216435522489186696123693958610272 : Int) * 5105590701352293416695929 * 5693196946067773515287934208516211152404859413048705904150326782625869031585 := rfl
  have hBridge23 : ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH2) = N3.frac (4174277562372601647885171906767203740795076564946642190811159033216435522489186696123693958610272) (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 + (4174277562372601647885171906767203740795076564946642190811159033216435522489186696123693958610272 : Int) * 3) * (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) = (9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427 : Int) * 3 * 29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH2)) = N3.frac (9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427) (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427 : Int) * 29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 = (9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427 : Int) * 29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH2)) = q11EdgeS000G034082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 1 4 q11EdgeS000G034082F00LogH2 q11EdgeS000G034082F00LogH1 q11EdgeS000G034082F00LogH2_exact hBridge32
theorem q11EdgeS000G034082F00LogH0_exact : hsum (q11EdgeS000G034082F00LogY ^ 2) 0 6 = q11EdgeS000G034082F00LogH0 := by
  have hBridge1 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt2 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge6 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge8 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F00LogH0 = N3.frac (148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692) (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F00LogH1 = N3.frac (9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427) (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465) := rfl
  have hInt19 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3664143074768174315641 : Int) * (9693218740499338861474952768305192799771792773408371233196928062800531549069569489928367011839249427 : Int) * (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) = (35517340320213737463194089210989076858174123185638792482428007794468326154267060383280284895785078560732814171288826387707 : Int) * 5105590701352293416695929 * 29067133388810898779481202789195276788092993090530273773018350711301945340641240909696729953641917465 := rfl
  have hBridge23 : ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH1) = N3.frac (35517340320213737463194089210989076858174123185638792482428007794468326154267060383280284895785078560732814171288826387707) (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 + (35517340320213737463194089210989076858174123185638792482428007794468326154267060383280284895785078560732814171288826387707 : Int) * 1) * (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) = (148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692 : Int) * 1 * 148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH1)) = N3.frac (148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692) (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692 : Int) * 148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 = (148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692 : Int) * 148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F00LogY ^ 2) * q11EdgeS000G034082F00LogH1)) = q11EdgeS000G034082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 0 5 q11EdgeS000G034082F00LogH1 q11EdgeS000G034082F00LogH0 q11EdgeS000G034082F00LogH1_exact hBridge32
theorem q11EdgeS000G034082F00LogP0_exact : (q11EdgeS000G034082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F00LogP0 := by
  have hBridge1 : q11EdgeS000G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082F00LogP1_exact : (q11EdgeS000G034082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F00LogP1 := by
  have hBridge1 : q11EdgeS000G034082F00LogP1 = N3.frac (3664143074768174315641) (5105590701352293416695929) := rfl
  have hBridge2 : q11EdgeS000G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt4 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge8 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge10 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3664143074768174315641 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 1 * 5105590701352293416695929 := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogP0 * (q11EdgeS000G034082F00LogY ^ 2)) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3664143074768174315641 : Int) * 5105590701352293416695929 = (3664143074768174315641 : Int) * 5105590701352293416695929 := rfl
  have hBridge19 : (q11EdgeS000G034082F00LogP0 * (q11EdgeS000G034082F00LogY ^ 2)) = q11EdgeS000G034082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 0 q11EdgeS000G034082F00LogP0 q11EdgeS000G034082F00LogP1 q11EdgeS000G034082F00LogP0_exact hBridge19
theorem q11EdgeS000G034082F00LogP2_exact : (q11EdgeS000G034082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F00LogP2 := by
  have hBridge1 : q11EdgeS000G034082F00LogP2 = N3.frac (13425944472371570673151411820078518697240881) (26067056409735003385736617145359749465891245173041) := rfl
  have hBridge2 : q11EdgeS000G034082F00LogP1 = N3.frac (3664143074768174315641) (5105590701352293416695929) := rfl
  have hBridge3 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt4 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge8 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge10 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge9.trans hBridge8
  have hInt11 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26067056409735003385736617145359749465891245173041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3664143074768174315641 : Int) * (3664143074768174315641 : Int) * (26067056409735003385736617145359749465891245173041 : Int) = (13425944472371570673151411820078518697240881 : Int) * 5105590701352293416695929 * 5105590701352293416695929 := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogP1 * (q11EdgeS000G034082F00LogY ^ 2)) = N3.frac (13425944472371570673151411820078518697240881) (26067056409735003385736617145359749465891245173041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26067056409735003385736617145359749465891245173041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26067056409735003385736617145359749465891245173041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13425944472371570673151411820078518697240881 : Int) * 26067056409735003385736617145359749465891245173041 = (13425944472371570673151411820078518697240881 : Int) * 26067056409735003385736617145359749465891245173041 := rfl
  have hBridge19 : (q11EdgeS000G034082F00LogP1 * (q11EdgeS000G034082F00LogY ^ 2)) = q11EdgeS000G034082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 1 q11EdgeS000G034082F00LogP1 q11EdgeS000G034082F00LogP2 q11EdgeS000G034082F00LogP1_exact hBridge19
theorem q11EdgeS000G034082F00LogP3_exact : (q11EdgeS000G034082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F00LogP3 := by
  have hBridge1 : q11EdgeS000G034082F00LogP3 = N3.frac (49194581460662340743427361507974789888336451348946230637102919721) (133087720817168731526211449030249091874399310954385332824293353360085250089) := rfl
  have hBridge2 : q11EdgeS000G034082F00LogP2 = N3.frac (13425944472371570673151411820078518697240881) (26067056409735003385736617145359749465891245173041) := rfl
  have hBridge3 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt4 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge8 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge10 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge9.trans hBridge8
  have hInt11 : (26067056409735003385736617145359749465891245173041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133087720817168731526211449030249091874399310954385332824293353360085250089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13425944472371570673151411820078518697240881 : Int) * (3664143074768174315641 : Int) * (133087720817168731526211449030249091874399310954385332824293353360085250089 : Int) = (49194581460662340743427361507974789888336451348946230637102919721 : Int) * 26067056409735003385736617145359749465891245173041 * 5105590701352293416695929 := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogP2 * (q11EdgeS000G034082F00LogY ^ 2)) = N3.frac (49194581460662340743427361507974789888336451348946230637102919721) (133087720817168731526211449030249091874399310954385332824293353360085250089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133087720817168731526211449030249091874399310954385332824293353360085250089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133087720817168731526211449030249091874399310954385332824293353360085250089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49194581460662340743427361507974789888336451348946230637102919721 : Int) * 133087720817168731526211449030249091874399310954385332824293353360085250089 = (49194581460662340743427361507974789888336451348946230637102919721 : Int) * 133087720817168731526211449030249091874399310954385332824293353360085250089 := rfl
  have hBridge19 : (q11EdgeS000G034082F00LogP2 * (q11EdgeS000G034082F00LogY ^ 2)) = q11EdgeS000G034082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 2 q11EdgeS000G034082F00LogP2 q11EdgeS000G034082F00LogP3 q11EdgeS000G034082F00LogP2_exact hBridge19
theorem q11EdgeS000G034082F00LogP4_exact : (q11EdgeS000G034082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F00LogP4 := by
  have hBridge1 : q11EdgeS000G034082F00LogP4 = N3.frac (180255984975204733234447097454703486731136081578332908510278532727043245133562137656161) (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681) := rfl
  have hBridge2 : q11EdgeS000G034082F00LogP3 = N3.frac (49194581460662340743427361507974789888336451348946230637102919721) (133087720817168731526211449030249091874399310954385332824293353360085250089) := rfl
  have hBridge3 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt4 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge8 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge10 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge9.trans hBridge8
  have hInt11 : (133087720817168731526211449030249091874399310954385332824293353360085250089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49194581460662340743427361507974789888336451348946230637102919721 : Int) * (3664143074768174315641 : Int) * (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 : Int) = (180255984975204733234447097454703486731136081578332908510278532727043245133562137656161 : Int) * 133087720817168731526211449030249091874399310954385332824293353360085250089 * 5105590701352293416695929 := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogP3 * (q11EdgeS000G034082F00LogY ^ 2)) = N3.frac (180255984975204733234447097454703486731136081578332908510278532727043245133562137656161) (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180255984975204733234447097454703486731136081578332908510278532727043245133562137656161 : Int) * 679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 = (180255984975204733234447097454703486731136081578332908510278532727043245133562137656161 : Int) * 679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 := rfl
  have hBridge19 : (q11EdgeS000G034082F00LogP3 * (q11EdgeS000G034082F00LogY ^ 2)) = q11EdgeS000G034082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 3 q11EdgeS000G034082F00LogP3 q11EdgeS000G034082F00LogP4 q11EdgeS000G034082F00LogP3_exact hBridge19
theorem q11EdgeS000G034082F00LogP5_exact : (q11EdgeS000G034082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F00LogP5 := by
  have hBridge1 : q11EdgeS000G034082F00LogP5 = N3.frac (660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201) (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649) := rfl
  have hBridge2 : q11EdgeS000G034082F00LogP4 = N3.frac (180255984975204733234447097454703486731136081578332908510278532727043245133562137656161) (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681) := rfl
  have hBridge3 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt4 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge8 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge10 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge9.trans hBridge8
  have hInt11 : (679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (180255984975204733234447097454703486731136081578332908510278532727043245133562137656161 : Int) * (3664143074768174315641 : Int) * (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 : Int) = (660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201 : Int) * 679491429868306724715145000266902574267108929389019386901727678965500020950054982304598882033187681 * 5105590701352293416695929 := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogP4 * (q11EdgeS000G034082F00LogY ^ 2)) = N3.frac (660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201) (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201 : Int) * 3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 = (660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201 : Int) * 3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 := rfl
  have hBridge19 : (q11EdgeS000G034082F00LogP4 * (q11EdgeS000G034082F00LogY ^ 2)) = q11EdgeS000G034082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 4 q11EdgeS000G034082F00LogP4 q11EdgeS000G034082F00LogP5 q11EdgeS000G034082F00LogP4_exact hBridge19
theorem q11EdgeS000G034082F00LogP6_exact : (q11EdgeS000G034082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F00LogP6 := by
  have hBridge1 : q11EdgeS000G034082F00LogP6 = N3.frac (2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841) (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921) := rfl
  have hBridge2 : q11EdgeS000G034082F00LogP5 = N3.frac (660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201) (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649) := rfl
  have hBridge3 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hInt4 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge8 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge10 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge9.trans hBridge8
  have hInt11 : (3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (660483719032412502911539224664290177123828857383014498817090972631230115846515977925342820313484511942314201 : Int) * (3664143074768174315641 : Int) * (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 : Int) = (2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841 : Int) * 3469205125984200825765319184711831190954747404561141736059877321383176380009545693516427500827296503942864289883082565650649 * 5105590701352293416695929 := rfl
  have hBridge15 : (q11EdgeS000G034082F00LogP5 * (q11EdgeS000G034082F00LogY ^ 2)) = N3.frac (2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841) (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841 : Int) * 17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 = (2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841 : Int) * 17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 := rfl
  have hBridge19 : (q11EdgeS000G034082F00LogP5 * (q11EdgeS000G034082F00LogY ^ 2)) = q11EdgeS000G034082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00LogY ^ 2) 5 q11EdgeS000G034082F00LogP5 q11EdgeS000G034082F00LogP6 q11EdgeS000G034082F00LogP5_exact hBridge19
def q11EdgeS000G034082F00LogPositive : QI := ⟨((2345294797635 : Rat) / 1099511627776), ((586323699409 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082F00LogPositive_exact : logPos q11EdgeS000G034082F00LogArgument q11EdgeS000G034082F00LogK = q11EdgeS000G034082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082F00LogArgument q11EdgeS000G034082F00LogK q11EdgeS000G034082F00LogDown q11EdgeS000G034082F00LogUp q11EdgeS000G034082F00LogY q11EdgeS000G034082F00LogH0 q11EdgeS000G034082F00LogP6 q11EdgeS000G034082F00LogPositive
    q11EdgeS000G034082F00LogDown_exact q11EdgeS000G034082F00LogUp_exact q11EdgeS000G034082F00LogY_exact q11EdgeS000G034082F00LogH0_exact q11EdgeS000G034082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F00LogDown = N3.frac (1160043793397) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082F00LogUp = N3.frac (580021896699) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G034082F00LogY = N3.frac (60532165621) (2259555421173) := rfl
  have hBridge7 : q11EdgeS000G034082F00LogH0 = N3.frac (148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692) (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985) := rfl
  have hBridge8 : q11EdgeS000G034082F00LogP6 = N3.frac (2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841) (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160043793397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160043793396 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259555421173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259555421172 rfl
  have hInt15 : (0 : Int) * 2259555421173 ≤ (60532165621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60532165621 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G034082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60532165621 : Int) * (148440403285199915728535181435217101134366813096078924168377180089185902359895943949697123375841246636116594103614265245887692 : Int) * (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 : Int) = (8985419076507753796974934478361846047956998905297801223447707155955544592707556027489199164973692971580518794546410738562298061309436732 : Int) * 2259555421173 * 148404885944879701991071987346006112057508638972893285375894752081391434033741676889313843090945461557555861289442976419499985 := rfl
  have hBridge21 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0) = N3.frac (8985419076507753796974934478361846047956998905297801223447707155955544592707556027489199164973692971580518794546410738562298061309436732) (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8985419076507753796974934478361846047956998905297801223447707155955544592707556027489199164973692971580518794546410738562298061309436732 : Int) * (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 : Int) = (17970838153015507593949868956723692095913997810595602446895414311911089185415112054978398329947385943161037589092821477124596122618873464 : Int) * 1 * 335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) = N3.frac (17970838153015507593949868956723692095913997810595602446895414311911089185415112054978398329947385943161037589092821477124596122618873464) (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40022017105040143701016230114200231908999467396504872092775604717964141421277864399979463224549446295994525453892802758362956313620448624377954485285180679611333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60532165621 : Int) * (2420106845089742882914067285854272391502929602924442247316029233041044847014663422849868344864252867224324665171333977022970717841 : Int) * (40022017105040143701016230114200231908999467396504872092775604717964141421277864399979463224549446295994525453892802758362956313620448624377954485285180679611333 : Int) = (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261 : Int) * 2259555421173 * 17712341432308647335995939762821570699606812461305366467030231040820269152945002200289017758905169258826482739374163482600954549072104165657674507921 := rfl
  have hBridge31 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) = N3.frac (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261) (40022017105040143701016230114200231908999467396504872092775604717964141421277864399979463224549446295994525453892802758362956313620448624377954485285180679611333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259555421173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60532165621 : Int) * (60532165621 : Int) * (5105590701352293416695929 : Int) = (3664143074768174315641 : Int) * 2259555421173 * 2259555421173 := rfl
  have hBridge36 : (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) = N3.frac (3664143074768174315641) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G034082F00LogY ^ 2) = (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogY) := pow_two q11EdgeS000G034082F00LogY
  have hBridge38 : (q11EdgeS000G034082F00LogY ^ 2) = N3.frac (3664143074768174315641) (5105590701352293416695929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5105590701352293416695929 - (3664143074768174315641 : Int) * 1) * (5105590701352293416695929 : Int) = (5101926558277525242380288 : Int) * 1 * 5105590701352293416695929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2)) = N3.frac (5101926558277525242380288) (5105590701352293416695929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40022017105040143701016230114200231908999467396504872092775604717964141421277864399979463224549446295994525453892802758362956313620448624377954485285180679611333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5105590701352293416695929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39993294395878431085054824485147172366467871994015867992504479904624469649842585988435405084871998846907290414423512825434944854273238745692017789661419747147776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5101926558277525242380288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261 : Int) * 5105590701352293416695929 * (39993294395878431085054824485147172366467871994015867992504479904624469649842585988435405084871998846907290414423512825434944854273238745692017789661419747147776 : Int) = (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261 : Int) * 40022017105040143701016230114200231908999467396504872092775604717964141421277864399979463224549446295994525453892802758362956313620448624377954485285180679611333 * (5101926558277525242380288 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))) = N3.frac (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261) (39993294395878431085054824485147172366467871994015867992504479904624469649842585988435405084871998846907290414423512825434944854273238745692017789661419747147776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39993294395878431085054824485147172366467871994015867992504479904624469649842585988435405084871998846907290414423512825434944854273238745692017789661419747147776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261 : Int) * (19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 : Int) = (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261 : Int) * 1 * 39993294395878431085054824485147172366467871994015867992504479904624469649842585988435405084871998846907290414423512825434944854273238745692017789661419747147776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2)))) = N3.frac (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261) (19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G034082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G034082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G034082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G034082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((580021896699 : Int) * 1099511627776 - (1160043793397 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G034082F00LogUp - q11EdgeS000G034082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160043793397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160043793397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160043793397 : Int) = (1 : Int) * 1099511627776 * (1160043793397 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G034082F00LogUp - q11EdgeS000G034082F00LogDown) / q11EdgeS000G034082F00LogDown) = N3.frac (1) (1160043793397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17970838153015507593949868956723692095913997810595602446895414311911089185415112054978398329947385943161037589092821477124596122618873464 : Int) * 19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 - (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261 : Int) * 335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405) * (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) = (412586534013195812314872017192034501171890832108285050332194863450407618469689762393524431190241613057352494607713473540612455085750816131606716618333991434908859 : Int) * 335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 * 19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) = N3.frac (412586534013195812314872017192034501171890832108285050332194863450407618469689762393524431190241613057352494607713473540612455085750816131606716618333991434908859) (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G034082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((412586534013195812314872017192034501171890832108285050332194863450407618469689762393524431190241613057352494607713473540612455085750816131606716618333991434908859 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880) * (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 : Int) = (1566086025422261795903117408886276091211665930396778700226159020244193194837870032994929676617532788055227409672839751532472433662953329958826491590363498330164997211099286677963 : Int) * 7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) + ((q11EdgeS000G034082F00LogK : Rat) * L2.lo)) = N3.frac (1566086025422261795903117408886276091211665930396778700226159020244193194837870032994929676617532788055227409672839751532472433662953329958826491590363498330164997211099286677963) (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17970838153015507593949868956723692095913997810595602446895414311911089185415112054978398329947385943161037589092821477124596122618873464 : Int) * 19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 + (146494308367488106796860332058068766872903087830926104063583324262518132170380213727518986469368099321246943192026558638659072013784671544261 : Int) * 335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405) * (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) = (412586534013195812427672634635000343405473287792998000824330241080220718598648922075663392961434377627542114189126910017972601343611266283374202068948188523989829 : Int) * 335329064565313683095255391053366967009536166331481889567913548160988840103985621016716821228340508532456014736342091442129996136742182405 * 19996647197939215542527412242573586183233935997007933996252239952312234824921292994217702542435999423453645207211756412717472427136619372846008894830709873573888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) = N3.frac (412586534013195812427672634635000343405473287792998000824330241080220718598648922075663392961434377627542114189126910017972601343611266283374202068948188523989829) (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160043793397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((412586534013195812427672634635000343405473287792998000824330241080220718598648922075663392961434377627542114189126910017972601343611266283374202068948188523989829 : Int) * 1160043793397 + (1 : Int) * 7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880) * (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) = (412586534019832380128847240727226324648904772734276218445171907178496174774142509071584454508283371495430349346881875952390393399270636927798509861187945140652869 : Int) * 7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 * 1160043793397 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) + ((q11EdgeS000G034082F00LogUp - q11EdgeS000G034082F00LogDown) / q11EdgeS000G034082F00LogDown)) = N3.frac (412586534019832380128847240727226324648904772734276218445171907178496174774142509071584454508283371495430349346881875952390393399270636927798509861187945140652869) (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G034082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((412586534019832380128847240727226324648904772734276218445171907178496174774142509071584454508283371495430349346881875952390393399270636927798509861187945140652869 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880) * (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 : Int) = (1566086025422894708332647681470124245034434437568997372039610047142065425374342743015279241602886815979421678965259374120235924199437991008944029460407896550358969824770538919477 : Int) * 7698709171206597983873053713390830680545065358848054588557112381640210407594697802773815478837859778029653404776526218896226884447598458545713424509823301325946880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) + ((q11EdgeS000G034082F00LogUp - q11EdgeS000G034082F00LogDown) / q11EdgeS000G034082F00LogDown)) + ((q11EdgeS000G034082F00LogK : Rat) * L2.hi)) = N3.frac (1566086025422894708332647681470124245034434437568997372039610047142065425374342743015279241602886815979421678965259374120235924199437991008944029460407896550358969824770538919477) (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345294797635 : Int) * 734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 ≤ (1566086025422261795903117408886276091211665930396778700226159020244193194837870032994929676617532788055227409672839751532472433662953329958826491590363498330164997211099286677963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20212899481396711579352889288331455014588646956849253343360198489009283680644447637496045014859328978585000639496998545597906104696312715919949085631699354276989639569637900288 rfl
  have hInt114 : (1566086025422261795903117408886276091211665930396778700226159020244193194837870032994929676617532788055227409672839751532472433662953329958826491590363498330164997211099286677963 : Int) * 1099511627776 < ((2345294797635 : Int)+1) * 734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713993221124701271196626506901437401085976820767765327627128576920709268679384563399740691171917764720837206694690148489641016438600354244387498777930245733723010360430362099711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) + ((q11EdgeS000G034082F00LogK : Rat) * L2.lo))) = N3.frac (2345294797635) 1099511627776 := root129_rdn_cert (2345294797635 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345294797636 : Int)-1) * 734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 < (1566086025422894708332647681470124245034434437568997372039610047142065425374342743015279241602886815979421678965259374120235924199437991008944029460407896550358969824770538919477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716107475113889611315221944972969786770271257985117649881616106514052415557220729217596887583858691937775969754909897619419094175055892333760185561463802275920733042916460593151 rfl
  have hInt118 : (1566086025422894708332647681470124245034434437568997372039610047142065425374342743015279241602886815979421678965259374120235924199437991008944029460407896550358969824770538919477 : Int) * 1099511627776 ≤ (2345294797636 : Int) * 734206120606097982775979396189768856100565467724614580970488775409718552360029011037236736186777093699422207334187147035238922543296666960307447863561945088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18098645492208371460757451216799069330294209739496931088872668895666136802808281819639848602918401761646237579277249415819828368240774626547262302098142812079266957083539406848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) + ((q11EdgeS000G034082F00LogUp - q11EdgeS000G034082F00LogDown) / q11EdgeS000G034082F00LogDown)) + ((q11EdgeS000G034082F00LogK : Rat) * L2.hi))) = N3.frac (2345294797636) 1099511627776 := root129_rup_cert (2345294797636 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G034082F00LogPositive.lo = N3.frac (2345294797635) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G034082F00LogPositive.hi = N3.frac (586323699409) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345294797635 : Int) * 1099511627776 = (2345294797635 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) + ((q11EdgeS000G034082F00LogK : Rat) * L2.lo))) = q11EdgeS000G034082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345294797636 : Int) * 274877906944 = (586323699409 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F00LogY * q11EdgeS000G034082F00LogP6) / ((1 : Rat) - (q11EdgeS000G034082F00LogY ^ 2))))) + ((q11EdgeS000G034082F00LogUp - q11EdgeS000G034082F00LogDown) / q11EdgeS000G034082F00LogDown)) + ((q11EdgeS000G034082F00LogK : Rat) * L2.hi))) = q11EdgeS000G034082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G034082F00LogValue : QI := ⟨((2345294797635 : Rat) / 1099511627776), ((586323699409 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082F00LogValue_exact : logI q11EdgeS000G034082F00LogArgument = q11EdgeS000G034082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082F00LogArgument q11EdgeS000G034082F00LogK q11EdgeS000G034082F00LogPositive q11EdgeS000G034082F00LogValue q11EdgeS000G034082F00LogK_exact q11EdgeS000G034082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F00LogArgument = N3.frac (13206654686645016043294447337362288271342041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (13206654686645016043294447337362288271342041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13206654686645016043294447337362288271342040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F00LogPositive.lo = N3.frac (2345294797635) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082F00LogPositive.hi = N3.frac (586323699409) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G034082F00LogValue.lo = N3.frac (2345294797635) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082F00LogValue.hi = N3.frac (586323699409) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345294797635 : Int) * 1099511627776 = (2345294797635 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082F00LogPositive.lo = q11EdgeS000G034082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (586323699409 : Int) * 274877906944 = (586323699409 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G034082F00LogPositive.hi = q11EdgeS000G034082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082F00AtanMagnitude : Rat := ((3633306302546773054821 : Rat) / 75762777925000000000)
def q11EdgeS000G034082F00AtanReduced : Rat := ((75762777925000000000 : Rat) / 3633306302546773054821)
def q11EdgeS000G034082F00AtanRatio : Rat := ((75762777925000000000 : Rat) / 3633306302546773054821)
def q11EdgeS000G034082F00AtanDown : Rat := ((11463670875 : Rat) / 549755813888)
def q11EdgeS000G034082F00AtanUp : Rat := ((22927341751 : Rat) / 1099511627776)
def q11EdgeS000G034082F00AtanIndex : Nat := 0
theorem q11EdgeS000G034082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082F00AtanArgument = q11EdgeS000G034082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082F00AtanArgument = N3.frac (3633306302546773054821) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (3633306302546773054821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633306302546773054821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082F00AtanMagnitude = N3.frac (3633306302546773054821) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633306302546773054821 : Int) * 75762777925000000000 = (3633306302546773054821 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082F00AtanArgument = q11EdgeS000G034082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082F00AtanMagnitude = q11EdgeS000G034082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G034082F00AtanMagnitude = N3.frac (3633306302546773054821) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (3633306302546773054821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3557543524621773054820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (3633306302546773054821 : Int) = (75762777925000000000 : Int) * 1 * (3633306302546773054821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082F00AtanMagnitude) = N3.frac (75762777925000000000) (3633306302546773054821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082F00AtanReduced = N3.frac (75762777925000000000) (3633306302546773054821) := rfl
  have hInt14 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 3633306302546773054821 = (75762777925000000000 : Int) * 3633306302546773054821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082F00AtanMagnitude) = q11EdgeS000G034082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082F00AtanIndex_exact : atIdx q11EdgeS000G034082F00AtanReduced = q11EdgeS000G034082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G034082F00AtanReduced = N3.frac (75762777925000000000) (3633306302546773054821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633306302546773054821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633306302546773054820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 3633306302546773054821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3027204079146773054820 rfl
  have hBridge13 : q11EdgeS000G034082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082F00AtanIndex]
theorem q11EdgeS000G034082F00AtanRatio_exact : (q11EdgeS000G034082F00AtanReduced - (q11EdgeS000G034082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082F00AtanReduced * ((q11EdgeS000G034082F00AtanIndex : Rat) / 4)) = q11EdgeS000G034082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G034082F00AtanReduced = N3.frac (75762777925000000000) (3633306302546773054821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 3633306302546773054821) * (3633306302546773054821 : Int) = (75762777925000000000 : Int) * 3633306302546773054821 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082F00AtanReduced - ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (3633306302546773054821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633306302546773054821 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082F00AtanReduced * ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082F00AtanReduced * ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (3633306302546773054821 : Int) = (75762777925000000000 : Int) * 3633306302546773054821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F00AtanReduced - ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F00AtanReduced * ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (3633306302546773054821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082F00AtanRatio = N3.frac (75762777925000000000) (3633306302546773054821) := rfl
  have hInt35 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633306302546773054821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 3633306302546773054821 = (75762777925000000000 : Int) * 3633306302546773054821 := rfl
  have hBridge38 : ((q11EdgeS000G034082F00AtanReduced - ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F00AtanReduced * ((q11EdgeS000G034082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082F00AtanDown_exact : rdn q11EdgeS000G034082F00AtanRatio = q11EdgeS000G034082F00AtanDown := by
  have hBridge1 : q11EdgeS000G034082F00AtanRatio = N3.frac (75762777925000000000) (3633306302546773054821) := rfl
  have hInt2 : 0 < (3633306302546773054821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22927341750 : Int) * 3633306302546773054821 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229588457227447923250 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((22927341750 : Int)+1) * 3633306302546773054821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3403717845319325131570 rfl
  have hBridge5 : (rdn q11EdgeS000G034082F00AtanRatio) = N3.frac (22927341750) 1099511627776 := root129_rdn_cert (22927341750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22927341750 : Int) * 549755813888 = (11463670875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082F00AtanRatio) = q11EdgeS000G034082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082F00AtanUp_exact : rup q11EdgeS000G034082F00AtanRatio = q11EdgeS000G034082F00AtanUp := by
  have hBridge1 : q11EdgeS000G034082F00AtanRatio = N3.frac (75762777925000000000) (3633306302546773054821) := rfl
  have hInt2 : 0 < (3633306302546773054821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22927341751 : Int)-1) * 3633306302546773054821 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229588457227447923249 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (22927341751 : Int) * 3633306302546773054821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3403717845319325131571 rfl
  have hBridge5 : (rup q11EdgeS000G034082F00AtanRatio) = N3.frac (22927341751) 1099511627776 := root129_rup_cert (22927341751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F00AtanUp = N3.frac (22927341751) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22927341751 : Int) * 1099511627776 = (22927341751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082F00AtanRatio) = q11EdgeS000G034082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082F00AtanH0 : Rat := ((194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G034082F00AtanH1 : Rat := ((642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G034082F00AtanH2 : Rat := ((2125077876866472781656126017468553418608762234490351619619697029264636293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G034082F00AtanH3 : Rat := ((1004442687228579991886015150826028707953168107671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G034082F00AtanH4 : Rat := ((3323363262190857321051359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G034082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F00AtanP1 : Rat := ((131415749930323265625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G034082F00AtanP2 : Rat := ((17270099329749259393972034813164306640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G034082F00AtanP3 : Rat := ((2269563054790172111574575751851334284552612696720123291015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G034082F00AtanP4 : Rat := ((298256330859405818555728159782642405840133678564894481799666156828403472900390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G034082F00AtanP5 : Rat := ((39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G034082F00AtanP6 : Rat := ((5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G034082F00AtanH6_exact : hsum (-q11EdgeS000G034082F00AtanDown ^ 2) 6 0 = q11EdgeS000G034082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge8 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (-131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082F00AtanH5_exact : hsum (-q11EdgeS000G034082F00AtanDown ^ 2) 5 1 = q11EdgeS000G034082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge8 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (-131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-131415749930323265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH6)) = q11EdgeS000G034082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F00AtanDown ^ 2) 5 0 q11EdgeS000G034082F00AtanH6 q11EdgeS000G034082F00AtanH5 q11EdgeS000G034082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_30984d89dd59a292 : q11EdgeS000G034082F00AtanH4 = N3.frac (3323363262190857321051359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanH4_exact : hsum (-q11EdgeS000G034082F00AtanDown ^ 2) 4 2 = q11EdgeS000G034082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge8 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (-131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F00AtanH4 = N3.frac (3323363262190857321051359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30984d89dd59a292
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-131415749930323265625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-131415749930323265625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH5) = N3.frac (-131415749930323265625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-131415749930323265625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323363262190857321051359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH5)) = N3.frac (3323363262190857321051359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323363262190857321051359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323363262190857321051359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH5)) = q11EdgeS000G034082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F00AtanDown ^ 2) 4 1 q11EdgeS000G034082F00AtanH5 q11EdgeS000G034082F00AtanH4 q11EdgeS000G034082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d4dc9a52be91ddad : q11EdgeS000G034082F00AtanH3 = N3.frac (1004442687228579991886015150826028707953168107671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanH3_exact : hsum (-q11EdgeS000G034082F00AtanDown ^ 2) 3 3 = q11EdgeS000G034082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge8 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (-131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F00AtanH3 = N3.frac (1004442687228579991886015150826028707953168107671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d4dc9a52be91ddad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F00AtanH4 = N3.frac (3323363262190857321051359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30984d89dd59a292
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-131415749930323265625 : Int) * (3323363262190857321051359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-48526919487966339859738809487981151469359375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH4) = N3.frac (-48526919487966339859738809487981151469359375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-48526919487966339859738809487981151469359375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004442687228579991886015150826028707953168107671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH4)) = N3.frac (1004442687228579991886015150826028707953168107671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004442687228579991886015150826028707953168107671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004442687228579991886015150826028707953168107671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH4)) = q11EdgeS000G034082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F00AtanDown ^ 2) 3 2 q11EdgeS000G034082F00AtanH4 q11EdgeS000G034082F00AtanH3 q11EdgeS000G034082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_80b149c781de295b : q11EdgeS000G034082F00AtanH2 = N3.frac (2125077876866472781656126017468553418608762234490351619619697029264636293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanH2_exact : hsum (-q11EdgeS000G034082F00AtanDown ^ 2) 2 4 = q11EdgeS000G034082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge8 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (-131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F00AtanH2 = N3.frac (2125077876866472781656126017468553418608762234490351619619697029264636293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_80b149c781de295b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F00AtanH3 = N3.frac (1004442687228579991886015150826028707953168107671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d4dc9a52be91ddad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-131415749930323265625 : Int) * (1004442687228579991886015150826028707953168107671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-131999589004172974755757622554084149235865787625487874072086333109375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH3) = N3.frac (-131999589004172974755757622554084149235865787625487874072086333109375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-131999589004172974755757622554084149235865787625487874072086333109375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125077876866472781656126017468553418608762234490351619619697029264636293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH3)) = N3.frac (2125077876866472781656126017468553418608762234490351619619697029264636293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125077876866472781656126017468553418608762234490351619619697029264636293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125077876866472781656126017468553418608762234490351619619697029264636293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH3)) = q11EdgeS000G034082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F00AtanDown ^ 2) 2 3 q11EdgeS000G034082F00AtanH3 q11EdgeS000G034082F00AtanH2 q11EdgeS000G034082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e2e102732a43882 : q11EdgeS000G034082F00AtanH1 = N3.frac (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanH1_exact : hsum (-q11EdgeS000G034082F00AtanDown ^ 2) 1 5 = q11EdgeS000G034082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge8 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (-131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F00AtanH1 = N3.frac (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e2e102732a43882
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F00AtanH2 = N3.frac (2125077876866472781656126017468553418608762234490351619619697029264636293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_80b149c781de295b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-131415749930323265625 : Int) * (2125077876866472781656126017468553418608762234490351619619697029264636293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-55853740569749336740662372265904356762170287830664903519184301314598291699153217086330865625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH2) = N3.frac (-55853740569749336740662372265904356762170287830664903519184301314598291699153217086330865625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-55853740569749336740662372265904356762170287830664903519184301314598291699153217086330865625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH2)) = N3.frac (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH2)) = q11EdgeS000G034082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F00AtanDown ^ 2) 1 4 q11EdgeS000G034082F00AtanH2 q11EdgeS000G034082F00AtanH1 q11EdgeS000G034082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ef9a74e28c33e3bf : q11EdgeS000G034082F00AtanH0 = N3.frac (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanH0_exact : hsum (-q11EdgeS000G034082F00AtanDown ^ 2) 0 6 = q11EdgeS000G034082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge8 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (-131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F00AtanH0 = N3.frac (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef9a74e28c33e3bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F00AtanH1 = N3.frac (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e2e102732a43882
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-131415749930323265625 : Int) * (642297289426376987710155635442012883900058208751594971250076055698833232019860830785335072614517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-28135993322727074665842239985681850315595535706638448994944666415775544093112905956135769912614865980938987407359375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH1) = N3.frac (-28135993322727074665842239985681850315595535706638448994944666415775544093112905956135769912614865980938987407359375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-28135993322727074665842239985681850315595535706638448994944666415775544093112905956135769912614865980938987407359375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH1)) = N3.frac (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F00AtanDown ^ 2)) * q11EdgeS000G034082F00AtanH1)) = q11EdgeS000G034082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F00AtanDown ^ 2) 0 5 q11EdgeS000G034082F00AtanH1 q11EdgeS000G034082F00AtanH0 q11EdgeS000G034082F00AtanH1_exact hBridge33
theorem q11EdgeS000G034082F00AtanP0_exact : (q11EdgeS000G034082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1003848bc342c0b : q11EdgeS000G034082F00AtanP1 = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanP1_exact : (q11EdgeS000G034082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G034082F00AtanP1 = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1003848bc342c0b
  have hBridge2 : q11EdgeS000G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge10 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (131415749930323265625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00AtanP0 * (q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131415749930323265625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (131415749930323265625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F00AtanP0 * (q11EdgeS000G034082F00AtanDown ^ 2)) = q11EdgeS000G034082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00AtanDown ^ 2) 0 q11EdgeS000G034082F00AtanP0 q11EdgeS000G034082F00AtanP1 q11EdgeS000G034082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a67b909d74df57dd : q11EdgeS000G034082F00AtanP2 = N3.frac (17270099329749259393972034813164306640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanP2_exact : (q11EdgeS000G034082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G034082F00AtanP2 = N3.frac (17270099329749259393972034813164306640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a67b909d74df57dd
  have hBridge2 : q11EdgeS000G034082F00AtanP1 = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1003848bc342c0b
  have hBridge3 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge10 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131415749930323265625 : Int) * (131415749930323265625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17270099329749259393972034813164306640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00AtanP1 * (q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (17270099329749259393972034813164306640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17270099329749259393972034813164306640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17270099329749259393972034813164306640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F00AtanP1 * (q11EdgeS000G034082F00AtanDown ^ 2)) = q11EdgeS000G034082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00AtanDown ^ 2) 1 q11EdgeS000G034082F00AtanP1 q11EdgeS000G034082F00AtanP2 q11EdgeS000G034082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f665faeae7b98e8e : q11EdgeS000G034082F00AtanP3 = N3.frac (2269563054790172111574575751851334284552612696720123291015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanP3_exact : (q11EdgeS000G034082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G034082F00AtanP3 = N3.frac (2269563054790172111574575751851334284552612696720123291015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f665faeae7b98e8e
  have hBridge2 : q11EdgeS000G034082F00AtanP2 = N3.frac (17270099329749259393972034813164306640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a67b909d74df57dd
  have hBridge3 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge10 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17270099329749259393972034813164306640625 : Int) * (131415749930323265625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2269563054790172111574575751851334284552612696720123291015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00AtanP2 * (q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (2269563054790172111574575751851334284552612696720123291015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2269563054790172111574575751851334284552612696720123291015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2269563054790172111574575751851334284552612696720123291015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F00AtanP2 * (q11EdgeS000G034082F00AtanDown ^ 2)) = q11EdgeS000G034082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00AtanDown ^ 2) 2 q11EdgeS000G034082F00AtanP2 q11EdgeS000G034082F00AtanP3 q11EdgeS000G034082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe1e0a4436ca9554 : q11EdgeS000G034082F00AtanP4 = N3.frac (298256330859405818555728159782642405840133678564894481799666156828403472900390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanP4_exact : (q11EdgeS000G034082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G034082F00AtanP4 = N3.frac (298256330859405818555728159782642405840133678564894481799666156828403472900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe1e0a4436ca9554
  have hBridge2 : q11EdgeS000G034082F00AtanP3 = N3.frac (2269563054790172111574575751851334284552612696720123291015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f665faeae7b98e8e
  have hBridge3 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge10 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2269563054790172111574575751851334284552612696720123291015625 : Int) * (131415749930323265625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (298256330859405818555728159782642405840133678564894481799666156828403472900390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00AtanP3 * (q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (298256330859405818555728159782642405840133678564894481799666156828403472900390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298256330859405818555728159782642405840133678564894481799666156828403472900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (298256330859405818555728159782642405840133678564894481799666156828403472900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F00AtanP3 * (q11EdgeS000G034082F00AtanDown ^ 2)) = q11EdgeS000G034082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00AtanDown ^ 2) 3 q11EdgeS000G034082F00AtanP3 q11EdgeS000G034082F00AtanP4 q11EdgeS000G034082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00c71210ec4ea12b : q11EdgeS000G034082F00AtanP5 = N3.frac (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanP5_exact : (q11EdgeS000G034082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G034082F00AtanP5 = N3.frac (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00c71210ec4ea12b
  have hBridge2 : q11EdgeS000G034082F00AtanP4 = N3.frac (298256330859405818555728159782642405840133678564894481799666156828403472900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe1e0a4436ca9554
  have hBridge3 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge10 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298256330859405818555728159782642405840133678564894481799666156828403472900390625 : Int) * (131415749930323265625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00AtanP4 * (q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F00AtanP4 * (q11EdgeS000G034082F00AtanDown ^ 2)) = q11EdgeS000G034082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00AtanDown ^ 2) 4 q11EdgeS000G034082F00AtanP4 q11EdgeS000G034082F00AtanP5 q11EdgeS000G034082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_538683105df0aaef : q11EdgeS000G034082F00AtanP6 = N3.frac (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanP6_exact : (q11EdgeS000G034082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G034082F00AtanP6 = N3.frac (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_538683105df0aaef
  have hBridge2 : q11EdgeS000G034082F00AtanP5 = N3.frac (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00c71210ec4ea12b
  have hBridge3 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11463670875 : Int) * (11463670875 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (131415749930323265625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F00AtanDown ^ 2) = (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanDown) := pow_two q11EdgeS000G034082F00AtanDown
  have hBridge10 : (q11EdgeS000G034082F00AtanDown ^ 2) = N3.frac (131415749930323265625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39195579391355433058911998224118871621402814821530588960706693740963652920799748040735721588134765625 : Int) * (131415749930323265625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F00AtanP5 * (q11EdgeS000G034082F00AtanDown ^ 2)) = N3.frac (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F00AtanP5 * (q11EdgeS000G034082F00AtanDown ^ 2)) = q11EdgeS000G034082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F00AtanDown ^ 2) 5 q11EdgeS000G034082F00AtanP5 q11EdgeS000G034082F00AtanP6 q11EdgeS000G034082F00AtanP5_exact hBridge19
def q11EdgeS000G034082F00AtanSeries : QI := ⟨((8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Rat) / (1001 * 2 ^ 507)), ((8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G034082F00AtanShifted : QI := ⟨((8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Rat) / (1001 * 2 ^ 507)), ((8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G034082F00AtanPositive : QI := ⟨((61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969 : Rat) / (95462799072265625 * 2 ^ 507)), ((61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G034082F00AtanValue : QI := ⟨((426046201659 : Rat) / 274877906944), ((852092403319 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3fc4afd21e594d4b : q11EdgeS000G034082F00AtanSeries.lo = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25f2cb182e2b7d20 : q11EdgeS000G034082F00AtanSeries.hi = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanSeries_exact : atser q11EdgeS000G034082F00AtanRatio = q11EdgeS000G034082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082F00AtanRatio q11EdgeS000G034082F00AtanDown q11EdgeS000G034082F00AtanUp q11EdgeS000G034082F00AtanH0 q11EdgeS000G034082F00AtanP6 q11EdgeS000G034082F00AtanSeries
    q11EdgeS000G034082F00AtanDown_exact q11EdgeS000G034082F00AtanUp_exact q11EdgeS000G034082F00AtanH0_exact q11EdgeS000G034082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F00AtanDown = N3.frac (11463670875) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082F00AtanUp = N3.frac (22927341751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082F00AtanH0 = N3.frac (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef9a74e28c33e3bf
  have hBridge7 : q11EdgeS000G034082F00AtanP6 = N3.frac (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_538683105df0aaef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11463670875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11463670875 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (11463670875 : Int) * (194144950542509266483445267373522046981117359589147082730654245229707141345845140987093368334160249411914123748824629873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (2225613815062478927603885181246432436147816750079007378390616540734901441025873244994010997477960118766095818420546724957765048875 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanH0) = N3.frac (2225613815062478927603885181246432436147816750079007378390616540734901441025873244994010997477960118766095818420546724957765048875) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11463670875 : Int) * (5150916459668497778086017750162344576517964625493349003015890810036576559252989987492058447494651773013174533843994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (59048410998259870133646894927269096043543199991548387472083554641196460387016213076279324718342156248558239894919097423553466796875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanP6) = N3.frac (59048410998259870133646894927269096043543199991548387472083554641196460387016213076279324718342156248558239894919097423553466796875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (59048410998259870133646894927269096043543199991548387472083554641196460387016213076279324718342156248558239894919097423553466796875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (59048410998259870133646894927269096043543199991548387472083554641196460387016213076279324718342156248558239894919097423553466796875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanP6) / (13 : Rat)) = N3.frac (59048410998259870133646894927269096043543199991548387472083554641196460387016213076279324718342156248558239894919097423553466796875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2225613815062478927603885181246432436147816750079007378390616540734901441025873244994010997477960118766095818420546724957765048875 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (59048410998259870133646894927269096043543199991548387472083554641196460387016213076279324718342156248558239894919097423553466796875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanH0) - ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanP6) / (13 : Rat))) = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2225613815062478927603885181246432436147816750079007378390616540734901441025873244994010997477960118766095818420546724957765048875 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (59048410998259870133646894927269096043543199991548387472083554641196460387016213076279324718342156248558239894919097423553466796875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8744456517940159432297969218864077343309118573667460551545112075851484308615179494416976233874293285946930011092766082656407575153427125272491720757503375 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanH0) + ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanP6) / (13 : Rat))) = N3.frac (8744456517940159432297969218864077343309118573667460551545112075851484308615179494416976233874293285946930011092766082656407575153427125272491720757503375) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22927341751 : Int) * 549755813888 - (11463670875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G034082F00AtanUp - q11EdgeS000G034082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((8744456517940159432297969218864077343309118573667460551545112075851484308615179494416976233874293285946930011092766082656407575153427125272491720757503375 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanH0) + ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F00AtanUp - q11EdgeS000G034082F00AtanDown)) = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082F00AtanSeries.lo = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fc4afd21e594d4b
  have hBridge52 : q11EdgeS000G034082F00AtanSeries.hi = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25f2cb182e2b7d20
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanH0) - ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanP6) / (13 : Rat))) = q11EdgeS000G034082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanH0) + ((q11EdgeS000G034082F00AtanDown * q11EdgeS000G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F00AtanUp - q11EdgeS000G034082F00AtanDown)) = q11EdgeS000G034082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0292f45f516c305c : q11EdgeS000G034082F00AtanShifted.lo = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f9491e85ccef480 : q11EdgeS000G034082F00AtanShifted.hi = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanShifted_exact : atanS q11EdgeS000G034082F00AtanReduced = q11EdgeS000G034082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082F00AtanReduced q11EdgeS000G034082F00AtanRatio q11EdgeS000G034082F00AtanIndex q11EdgeS000G034082F00AtanSeries q11EdgeS000G034082F00AtanShifted
    q11EdgeS000G034082F00AtanIndex_exact q11EdgeS000G034082F00AtanRatio_exact q11EdgeS000G034082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F00AtanSeries.lo = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fc4afd21e594d4b
  have hBridge5 : q11EdgeS000G034082F00AtanSeries.hi = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25f2cb182e2b7d20
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082F00AtanSeries.lo) = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082F00AtanSeries.hi) = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082F00AtanShifted.lo = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0292f45f516c305c
  have hBridge17 : q11EdgeS000G034082F00AtanShifted.hi = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f9491e85ccef480
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082F00AtanSeries.lo) = q11EdgeS000G034082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082F00AtanSeries.hi) = q11EdgeS000G034082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1e80b3e24d931601 : q11EdgeS000G034082F00AtanPositive.lo = N3.frac (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b4c328482bb1f63 : q11EdgeS000G034082F00AtanPositive.hi = N3.frac (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F00AtanPositive_exact : atanP q11EdgeS000G034082F00AtanMagnitude = q11EdgeS000G034082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082F00AtanMagnitude q11EdgeS000G034082F00AtanReduced q11EdgeS000G034082F00AtanShifted q11EdgeS000G034082F00AtanPositive
    q11EdgeS000G034082F00AtanReduced_exact q11EdgeS000G034082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F00AtanMagnitude = N3.frac (3633306302546773054821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (3633306302546773054821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3557543524621773054820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082F00AtanShifted.lo = N3.frac (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0292f45f516c305c
  have hBridge24 : q11EdgeS000G034082F00AtanShifted.hi = N3.frac (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f9491e85ccef480
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (8744456518321613326202547859441833547779694681095969675178856719651535104096746524514459801469560181597144301025747864645241563131740531480373504643196303 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F00AtanShifted.hi) = N3.frac (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (8744456517940159432288875763570345323308536951848661110754406423052785856944478627002231978974692789133182995086141390594129606209609584269264486870784625 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F00AtanShifted.lo) = N3.frac (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082F00AtanPositive.lo = N3.frac (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e80b3e24d931601
  have hBridge46 : q11EdgeS000G034082F00AtanPositive.hi = N3.frac (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b4c328482bb1f63
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F00AtanShifted.hi) = q11EdgeS000G034082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F00AtanShifted.lo) = q11EdgeS000G034082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082F00AtanValue_exact : atanI q11EdgeS000G034082F00AtanArgument = q11EdgeS000G034082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082F00AtanArgument q11EdgeS000G034082F00AtanMagnitude q11EdgeS000G034082F00AtanPositive q11EdgeS000G034082F00AtanValue
    q11EdgeS000G034082F00AtanMagnitude_exact q11EdgeS000G034082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F00AtanArgument = N3.frac (3633306302546773054821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (3633306302546773054821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633306302546773054821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F00AtanPositive.lo = N3.frac (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e80b3e24d931601
  have hBridge10 : q11EdgeS000G034082F00AtanPositive.hi = N3.frac (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b4c328482bb1f63
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1704184806636 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24236173816691072872519233702625620844231704144921258724752538076155116774890129130267260003188857264934842087598877560722250529861970716409516398065331749133473697234944 rfl
  have hInt13 : (61995308916526293162634712198030318186483569126518137950289647474832812155982260220285765164671422326259771651651792117089287493912439893520092477636725732736928086295969 : Int) * 1099511627776 < ((1704184806636 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15762166008797672389726895283268260398063934137416483636975668216132846240259763807210198034143052663141788415473481217112545292921614225562918368987468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G034082F00AtanPositive.lo) = N3.frac (1704184806636) 1099511627776 := root129_rdn_cert (1704184806636 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1704184806638 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24236174037537789419630958753338854708433835923151307317847699715784253574549735563421327719475846780218803703021151363537407562007062236016439932669703023354471207927807 rfl
  have hInt17 : (61995308916562671440986566241505857637327037561483552158253640533702725092563570843413639060109002253637890114966542188928453753891841580293626676493648616362500709349983 : Int) * 1099511627776 ≤ (1704184806638 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15762165787950955842615170232555026533861802359186435043880506576503709440600157374056130317856063147857826800051207414297388260776522705955994834383096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G034082F00AtanPositive.hi) = N3.frac (1704184806638) 1099511627776 := root129_rup_cert (1704184806638 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082F00AtanValue.lo = N3.frac (426046201659) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G034082F00AtanValue.hi = N3.frac (852092403319) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704184806636 : Int) * 274877906944 = (426046201659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082F00AtanPositive.lo) = q11EdgeS000G034082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704184806638 : Int) * 549755813888 = (852092403319 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082F00AtanPositive.hi) = q11EdgeS000G034082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082F00 : EV := ⟨⟨((315649627327 : Rat) / 1099511627776), ((157824813665 : Rat) / 549755813888)⟩, ⟨((2345294797635 : Rat) / 2199023255552), ((586323699409 : Rat) / 549755813888)⟩, ⟨((426046201659 : Rat) / 274877906944), ((852092403319 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G034082F00AtU_exact : edge q11EdgeS000G034082F00U q11EdgeS000G034082Y = q11EdgeS000G034082F00 := by
  refine q11Edge082_exact q11EdgeS000G034082F00U q11EdgeS000G034082Y q11EdgeS000G034082F00LogArgument q11EdgeS000G034082F00AtanArgument q11EdgeS000G034082F00LogValue q11EdgeS000G034082F00AtanValue q11EdgeS000G034082F00
    q11EdgeS000G034082F00LogArgument_exact q11EdgeS000G034082F00AtanArgument_exact q11EdgeS000G034082F00LogValue_exact q11EdgeS000G034082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F00U = N3.frac (3633306302546773054821) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (3633306302546773054821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633306302546773054821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082F00LogValue.lo = N3.frac (2345294797635) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082F00LogValue.hi = N3.frac (586323699409) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345294797635 : Int) * (2199023255552 : Int) = (2345294797635 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.lo) = N3.frac (2345294797635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (586323699409 : Int) * (549755813888 : Int) = (586323699409 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.hi) = N3.frac (586323699409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082F00AtanValue.lo = N3.frac (426046201659) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G034082F00AtanValue.hi = N3.frac (852092403319) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345294797635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146271542083 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.lo) - (1 : Rat)) = N3.frac (146271542083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633306302546773054821 : Int) * (146271542083 : Int) * (2750704645265010725456225239040000 : Int) = (531449315733399444964100367532143 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.lo) - (1 : Rat))) = N3.frac (531449315733399444964100367532143) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (426046201659 : Int) * (1074494002056644814631337984 : Int) = (100870136756501823679921875 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.lo) = N3.frac (100870136756501823679921875) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((531449315733399444964100367532143 : Int) * 1074494002056644814631337984 + (100870136756501823679921875 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (789676865830044113584700367532143 : Int) * 2750704645265010725456225239040000 * 1074494002056644814631337984 := rfl
  have hBridge57 : ((q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.lo)) = N3.frac (789676865830044113584700367532143) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((586323699409 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36567885521 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.hi) - (1 : Rat)) = N3.frac (36567885521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633306302546773054821 : Int) * (36567885521 : Int) * (687676161316252681364056309760000 : Int) = (132862328934258187816661785146741 : Int) * 1250875650505354645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.hi) - (1 : Rat))) = N3.frac (132862328934258187816661785146741) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (852092403319 : Int) * (2148988004113289629262675968 : Int) = (201740273513240406040859375 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.hi) = N3.frac (201740273513240406040859375) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((132862328934258187816661785146741 : Int) * 2148988004113289629262675968 + (201740273513240406040859375 : Int) * 687676161316252681364056309760000) * (687676161316252681364056309760000 : Int) = (197419216458495117749736785146741 : Int) * 687676161316252681364056309760000 * 2148988004113289629262675968 := rfl
  have hBridge77 : ((q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.hi)) = N3.frac (197419216458495117749736785146741) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (315649627327 : Int) * 2750704645265010725456225239040000 ≤ (789676865830044113584700367532143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1293386050485526799344518685523968 rfl
  have hInt80 : (789676865830044113584700367532143 : Int) * 1099511627776 < ((315649627327 : Int)+1) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457318594779483926111706553516031 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.lo))) = N3.frac (315649627327) 1099511627776 := root129_rdn_cert (315649627327 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687676161316252681364056309760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((315649627330 : Int)-1) * 687676161316252681364056309760000 < (197419216458495117749736785146741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30011877000525280723390500438015 rfl
  have hInt84 : (197419216458495117749736785146741 : Int) * 1099511627776 ≤ (315649627330 : Int) * 687676161316252681364056309760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657664284315727400640665809321984 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.hi))) = N3.frac (315649627330) 1099511627776 := root129_rup_cert (315649627330 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082F00.g.lo = N3.frac (315649627327) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (315649627327 : Int) * 1099511627776 = (315649627327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.lo))) = q11EdgeS000G034082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082F00.g.hi = N3.frac (157824813665) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (315649627330 : Int) * 549755813888 = (157824813665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F00AtanValue.hi))) = q11EdgeS000G034082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082F00.l.lo = N3.frac (2345294797635) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345294797635 : Int) * 2199023255552 = (2345294797635 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.lo) = q11EdgeS000G034082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082F00.l.hi = N3.frac (586323699409) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (586323699409 : Int) * 549755813888 = (586323699409 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F00LogValue.hi) = q11EdgeS000G034082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082F00.a.lo = N3.frac (426046201659) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426046201659 : Int) * 274877906944 = (426046201659 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G034082F00AtanValue.lo = q11EdgeS000G034082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082F00.a.hi = N3.frac (852092403319) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852092403319 : Int) * 549755813888 = (852092403319 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G034082F00AtanValue.hi = q11EdgeS000G034082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082F00_exact : edge (q11EdgeS000G034082X + frequencyEdge 0) q11EdgeS000G034082Y = q11EdgeS000G034082F00 := by
  rw [q11EdgeS000G034082F00U_exact]
  exact q11EdgeS000G034082F00AtU_exact

end Li2Lean.P0.Q11Data
end
