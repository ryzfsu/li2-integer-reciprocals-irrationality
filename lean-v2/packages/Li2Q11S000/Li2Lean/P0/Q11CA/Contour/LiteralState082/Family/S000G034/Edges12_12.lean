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
def q11EdgeS000G034082F03U : Rat := ((7385933254062836989821 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082F03LogArgument : Rat := ((54557750031990161008709940302357764457612041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082F03AtanArgument : Rat := ((7385933254062836989821 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082F03U_exact : q11EdgeS000G034082X + frequencyEdge 3 = q11EdgeS000G034082F03U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 2 + (7 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (7385933254062836989821 : Int) * 1250875650505354645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G034082X + frequencyEdge 3) = N3.frac (7385933254062836989821) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082F03U = N3.frac (7385933254062836989821) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7385933254062836989821 : Int) * 1250875650505354645000 = (7385933254062836989821 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X + frequencyEdge 3) = q11EdgeS000G034082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082F03LogArgument_exact : q11EdgeS000G034082F03U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082F03LogArgument := by
  have hBridge1 : q11EdgeS000G034082F03U = N3.frac (7385933254062836989821) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7385933254062836989821 : Int) * (7385933254062836989821 : Int) * (1564689893027194140345171817223076025000000 : Int) = (54552010033471248141404315302357764457612041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082F03U * q11EdgeS000G034082F03U) = N3.frac (54552010033471248141404315302357764457612041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03U ^ 2) = (q11EdgeS000G034082F03U * q11EdgeS000G034082F03U) := pow_two q11EdgeS000G034082F03U
  have hBridge8 : (q11EdgeS000G034082F03U ^ 2) = N3.frac (54552010033471248141404315302357764457612041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54552010033471248141404315302357764457612041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (54557750031990161008709940302357764457612041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082F03U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (54557750031990161008709940302357764457612041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082F03LogArgument = N3.frac (54557750031990161008709940302357764457612041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54557750031990161008709940302357764457612041 : Int) * 1564689893027194140345171817223076025000000 = (54557750031990161008709940302357764457612041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082F03U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082F03AtanArgument_exact : q11EdgeS000G034082F03U / q11EdgeS000G034082Y = q11EdgeS000G034082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G034082F03U = N3.frac (7385933254062836989821) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7385933254062836989821 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (7385933254062836989821 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082F03U / q11EdgeS000G034082Y) = N3.frac (7385933254062836989821) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082F03AtanArgument = N3.frac (7385933254062836989821) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7385933254062836989821 : Int) * 75762777925000000000 = (7385933254062836989821 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082F03U / q11EdgeS000G034082Y) = q11EdgeS000G034082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082F03LogK : Int := 5
def q11EdgeS000G034082F03LogDown : Rat := ((599029247073 : Rat) / 549755813888)
def q11EdgeS000G034082F03LogUp : Rat := ((1198058494147 : Rat) / 1099511627776)
def q11EdgeS000G034082F03LogY : Rat := ((49273433185 : Rat) / 1148785060961)
theorem q11EdgeS000G034082F03LogK_exact : logRed q11EdgeS000G034082F03LogArgument = q11EdgeS000G034082F03LogK := by
  have hBridge1 : q11EdgeS000G034082F03LogArgument = N3.frac (54557750031990161008709940302357764457612041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (210591583913246053512547144156215630845561 : Int) * 54557750031990161008709940302357764457612041 + (-7342926572978172855570621624846166044943189 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082F03LogArgument.num = (54557750031990161008709940302357764457612041 : Int) ∧ q11EdgeS000G034082F03LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (210591583913246053512547144156215630845561) (-7342926572978172855570621624846166044943189) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54557750031990161008709940302357764457612041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54557750031990161008709940302357764457612041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54557750031990161008709940302357764457612041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50070076576870212491045498151138432800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54557750031990161008709940302357764457612041 : Int) * 1 * (50070076576870212491045498151138432800000000 : Int) = (54557750031990161008709940302357764457612041 : Int) * 1564689893027194140345171817223076025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082F03LogArgument / pow2z (5 : Int)) = N3.frac (54557750031990161008709940302357764457612041) (50070076576870212491045498151138432800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50070076576870212491045498151138432800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50070076576870212491045498151138432799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54557750031990161008709940302357764457612041 : Int) * 3 ≤ (4 : Int) * 50070076576870212491045498151138432800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36607056211510366938052171697480437827163877 rfl
  have hBridge42 : (q11EdgeS000G034082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50070076576870212491045498151138432800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50070076576870212491045498151138432799999999 rfl
  have hInt45 : (2 : Int) * 50070076576870212491045498151138432800000000 ≤ (54557750031990161008709940302357764457612041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63533096942230058044038824604796427772836123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G034082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54557750031990161008709940302357764457612041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G034082F03LogDown_exact : rdn (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK) = q11EdgeS000G034082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogArgument = N3.frac (54557750031990161008709940302357764457612041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50070076576870212491045498151138432800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54557750031990161008709940302357764457612041 : Int) * 1 * (50070076576870212491045498151138432800000000 : Int) = (54557750031990161008709940302357764457612041 : Int) * 1564689893027194140345171817223076025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK) = N3.frac (54557750031990161008709940302357764457612041) (50070076576870212491045498151138432800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50070076576870212491045498151138432800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198058494146 : Int) * 50070076576870212491045498151138432800000000 ≤ (54557750031990161008709940302357764457612041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9584812797983551551833293546998565007650816 rfl
  have hInt18 : (54557750031990161008709940302357764457612041 : Int) * 1099511627776 < ((1198058494146 : Int)+1) * 50070076576870212491045498151138432800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40485263778886660939212204604139867792349183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK)) = N3.frac (1198058494146) 1099511627776 := root129_rdn_cert (1198058494146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F03LogDown = N3.frac (599029247073) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198058494146 : Int) * 549755813888 = (599029247073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK)) = q11EdgeS000G034082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F03LogUp_exact : rup (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK) = q11EdgeS000G034082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogArgument = N3.frac (54557750031990161008709940302357764457612041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50070076576870212491045498151138432800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54557750031990161008709940302357764457612041 : Int) * 1 * (50070076576870212491045498151138432800000000 : Int) = (54557750031990161008709940302357764457612041 : Int) * 1564689893027194140345171817223076025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK) = N3.frac (54557750031990161008709940302357764457612041) (50070076576870212491045498151138432800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50070076576870212491045498151138432800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198058494147 : Int)-1) * 50070076576870212491045498151138432800000000 < (54557750031990161008709940302357764457612041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9584812797983551551833293546998565007650815 rfl
  have hInt18 : (54557750031990161008709940302357764457612041 : Int) * 1099511627776 ≤ (1198058494147 : Int) * 50070076576870212491045498151138432800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40485263778886660939212204604139867792349184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK)) = N3.frac (1198058494147) 1099511627776 := root129_rup_cert (1198058494147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F03LogUp = N3.frac (1198058494147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198058494147 : Int) * 1099511627776 = (1198058494147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082F03LogArgument / pow2z q11EdgeS000G034082F03LogK)) = q11EdgeS000G034082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F03LogY_exact : logCoordinate q11EdgeS000G034082F03LogDown = q11EdgeS000G034082F03LogY := by
  have hBridge1 : q11EdgeS000G034082F03LogDown = N3.frac (599029247073) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599029247073 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49273433185 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082F03LogDown - (1 : Rat)) = N3.frac (49273433185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599029247073 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148785060961 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082F03LogDown + (1 : Rat)) = N3.frac (1148785060961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49273433185 : Int) * 549755813888 * (1148785060961 : Int) = (49273433185 : Int) * 549755813888 * (1148785060961 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082F03LogDown - (1 : Rat)) / (q11EdgeS000G034082F03LogDown + (1 : Rat))) = N3.frac (49273433185) (1148785060961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082F03LogDown = ((q11EdgeS000G034082F03LogDown - (1 : Rat)) / (q11EdgeS000G034082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082F03LogDown = N3.frac (49273433185) (1148785060961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt23 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49273433185 : Int) * 1148785060961 = (49273433185 : Int) * 1148785060961 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082F03LogDown = q11EdgeS000G034082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082F03LogH0 : Rat := ((2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468 : Rat) / 2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493)
def q11EdgeS000G034082F03LogH1 : Rat := ((701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671 : Rat) / 2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333)
def q11EdgeS000G034082F03LogH2 : Rat := ((1594913183008523917307215266453370024211239551566038594521784446570627473248 : Rat) / 7964085514504600022954602034668170604779563291365034269963765053548642321865)
def q11EdgeS000G034082F03LogH3 : Rat := ((172668145839433188872974580818689304783655616405359 : Rat) / 1206947422835842873639269320284811245703676132866613)
def q11EdgeS000G034082F03LogH4 : Rat := ((14538629120119383281876756 : Rat) / 130651004512429680138108579)
def q11EdgeS000G034082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F03LogP1 : Rat := ((2427871217836659244225 : Rat) / 1319707116287168486243521)
def q11EdgeS000G034082F03LogP2 : Rat := ((5894558650399662884681700634597148195850625 : Rat) / 1741626872778994045655511284682267309817714477441)
def q11EdgeS000G034082F03LogP3 : Rat := ((14311229289155444049705209120641625477618964165841331193493890625 : Rat) / 2298437377923405490030188177393411429950811916699865590177132771586909761)
def q11EdgeS000G034082F03LogP4 : Rat := ((34745821683001495128128672366142316666126560010780769805168240431400156392467312890625 : Rat) / 3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481)
def q11EdgeS000G034082F03LogP5 : Rat := ((84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625 : Rat) / 4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601)
def q11EdgeS000G034082F03LogP6 : Rat := ((204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625 : Rat) / 5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121)
theorem q11EdgeS000G034082F03LogH6_exact : hsum (q11EdgeS000G034082F03LogY ^ 2) 6 0 = q11EdgeS000G034082F03LogH6 := by
  have hBridge1 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt2 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge6 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge8 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082F03LogH5_exact : hsum (q11EdgeS000G034082F03LogY ^ 2) 5 1 = q11EdgeS000G034082F03LogH5 := by
  have hBridge1 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt2 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge6 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge8 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427871217836659244225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319707116287168486243521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH6)) = q11EdgeS000G034082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 5 0 q11EdgeS000G034082F03LogH6 q11EdgeS000G034082F03LogH5 q11EdgeS000G034082F03LogH6_exact hBridge32
theorem q11EdgeS000G034082F03LogH4_exact : hsum (q11EdgeS000G034082F03LogY ^ 2) 4 2 = q11EdgeS000G034082F03LogH4 := by
  have hBridge1 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt2 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge6 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge8 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogH4 = N3.frac (14538629120119383281876756) (130651004512429680138108579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14516778279158853348678731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427871217836659244225 : Int) * (1 : Int) * (14516778279158853348678731 : Int) = (2427871217836659244225 : Int) * 1319707116287168486243521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH5) = N3.frac (2427871217836659244225) (14516778279158853348678731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14516778279158853348678731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130651004512429680138108579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14516778279158853348678731 + (2427871217836659244225 : Int) * 9) * (130651004512429680138108579 : Int) = (14538629120119383281876756 : Int) * 9 * 14516778279158853348678731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH5)) = N3.frac (14538629120119383281876756) (130651004512429680138108579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130651004512429680138108579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130651004512429680138108579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14538629120119383281876756 : Int) * 130651004512429680138108579 = (14538629120119383281876756 : Int) * 130651004512429680138108579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH5)) = q11EdgeS000G034082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 4 1 q11EdgeS000G034082F03LogH5 q11EdgeS000G034082F03LogH4 q11EdgeS000G034082F03LogH5_exact hBridge32
theorem q11EdgeS000G034082F03LogH3_exact : hsum (q11EdgeS000G034082F03LogY ^ 2) 3 3 = q11EdgeS000G034082F03LogH3 := by
  have hBridge1 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt2 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge6 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge8 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogH3 = N3.frac (172668145839433188872974580818689304783655616405359) (1206947422835842873639269320284811245703676132866613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F03LogH4 = N3.frac (14538629120119383281876756) (130651004512429680138108579) := rfl
  have hInt19 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130651004512429680138108579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172421060405120410519895617183544463671953733266659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427871217836659244225 : Int) * (14538629120119383281876756 : Int) * (172421060405120410519895617183544463671953733266659 : Int) = (35297919187539764725566233592120158814554734100 : Int) * 1319707116287168486243521 * 130651004512429680138108579 := rfl
  have hBridge23 : ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH4) = N3.frac (35297919187539764725566233592120158814554734100) (172421060405120410519895617183544463671953733266659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172421060405120410519895617183544463671953733266659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1206947422835842873639269320284811245703676132866613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172421060405120410519895617183544463671953733266659 + (35297919187539764725566233592120158814554734100 : Int) * 7) * (1206947422835842873639269320284811245703676132866613 : Int) = (172668145839433188872974580818689304783655616405359 : Int) * 7 * 172421060405120410519895617183544463671953733266659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH4)) = N3.frac (172668145839433188872974580818689304783655616405359) (1206947422835842873639269320284811245703676132866613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1206947422835842873639269320284811245703676132866613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1206947422835842873639269320284811245703676132866613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172668145839433188872974580818689304783655616405359 : Int) * 1206947422835842873639269320284811245703676132866613 = (172668145839433188872974580818689304783655616405359 : Int) * 1206947422835842873639269320284811245703676132866613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH4)) = q11EdgeS000G034082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 3 2 q11EdgeS000G034082F03LogH4 q11EdgeS000G034082F03LogH3 q11EdgeS000G034082F03LogH4_exact hBridge32
theorem q11EdgeS000G034082F03LogH2_exact : hsum (q11EdgeS000G034082F03LogY ^ 2) 2 4 = q11EdgeS000G034082F03LogH2 := by
  have hBridge1 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt2 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge6 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge8 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogH2 = N3.frac (1594913183008523917307215266453370024211239551566038594521784446570627473248) (7964085514504600022954602034668170604779563291365034269963765053548642321865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F03LogH3 = N3.frac (172668145839433188872974580818689304783655616405359) (1206947422835842873639269320284811245703676132866613) := rfl
  have hInt19 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1206947422835842873639269320284811245703676132866613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1592817102900920004590920406933634120955912658273006853992753010709728464373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427871217836659244225 : Int) * (172668145839433188872974580818689304783655616405359 : Int) * (1592817102900920004590920406933634120955912658273006853992753010709728464373 : Int) = (419216021520782543258971903947180651065378658606348105806287172179801775 : Int) * 1319707116287168486243521 * 1206947422835842873639269320284811245703676132866613 := rfl
  have hBridge23 : ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH3) = N3.frac (419216021520782543258971903947180651065378658606348105806287172179801775) (1592817102900920004590920406933634120955912658273006853992753010709728464373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1592817102900920004590920406933634120955912658273006853992753010709728464373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7964085514504600022954602034668170604779563291365034269963765053548642321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1592817102900920004590920406933634120955912658273006853992753010709728464373 + (419216021520782543258971903947180651065378658606348105806287172179801775 : Int) * 5) * (7964085514504600022954602034668170604779563291365034269963765053548642321865 : Int) = (1594913183008523917307215266453370024211239551566038594521784446570627473248 : Int) * 5 * 1592817102900920004590920406933634120955912658273006853992753010709728464373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH3)) = N3.frac (1594913183008523917307215266453370024211239551566038594521784446570627473248) (7964085514504600022954602034668170604779563291365034269963765053548642321865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7964085514504600022954602034668170604779563291365034269963765053548642321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7964085514504600022954602034668170604779563291365034269963765053548642321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1594913183008523917307215266453370024211239551566038594521784446570627473248 : Int) * 7964085514504600022954602034668170604779563291365034269963765053548642321865 = (1594913183008523917307215266453370024211239551566038594521784446570627473248 : Int) * 7964085514504600022954602034668170604779563291365034269963765053548642321865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH3)) = q11EdgeS000G034082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 2 3 q11EdgeS000G034082F03LogH3 q11EdgeS000G034082F03LogH2 q11EdgeS000G034082F03LogH3_exact hBridge32
theorem q11EdgeS000G034082F03LogH1_exact : hsum (q11EdgeS000G034082F03LogY ^ 2) 1 5 = q11EdgeS000G034082F03LogH1 := by
  have hBridge1 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt2 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge6 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge8 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogH1 = N3.frac (701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671) (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F03LogH2 = N3.frac (1594913183008523917307215266453370024211239551566038594521784446570627473248) (7964085514504600022954602034668170604779563291365034269963765053548642321865) := rfl
  have hInt19 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7964085514504600022954602034668170604779563291365034269963765053548642321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427871217836659244225 : Int) * (1594913183008523917307215266453370024211239551566038594521784446570627473248 : Int) * (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) = (774448762394929508557335364846442775280664039160003602662848820595375640058879555533538617198560 : Int) * 1319707116287168486243521 * 7964085514504600022954602034668170604779563291365034269963765053548642321865 := rfl
  have hBridge23 : ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH2) = N3.frac (774448762394929508557335364846442775280664039160003602662848820595375640058879555533538617198560) (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 + (774448762394929508557335364846442775280664039160003602662848820595375640058879555533538617198560 : Int) * 3) * (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) = (701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671 : Int) * 3 * 2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH2)) = N3.frac (701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671) (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671 : Int) * 2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 = (701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671 : Int) * 2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH2)) = q11EdgeS000G034082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 1 4 q11EdgeS000G034082F03LogH2 q11EdgeS000G034082F03LogH1 q11EdgeS000G034082F03LogH2_exact hBridge32
theorem q11EdgeS000G034082F03LogH0_exact : hsum (q11EdgeS000G034082F03LogY ^ 2) 0 6 = q11EdgeS000G034082F03LogH0 := by
  have hBridge1 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt2 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge6 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge8 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F03LogH0 = N3.frac (2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468) (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F03LogH1 = N3.frac (701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671) (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333) := rfl
  have hInt19 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427871217836659244225 : Int) * (701458470643146679277970051851831540178461930308193084110932422169953943643200310480247916834057671 : Int) * (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) = (1703050831382217014831633281439584237406604202013251608425980309896148438379728452572035579132307953627968952758923699975 : Int) * 1319707116287168486243521 * 2102052065642255249308238149460955292209543798807099241524808720048075704009424292774143134650577333 := rfl
  have hBridge23 : ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH1) = N3.frac (1703050831382217014831633281439584237406604202013251608425980309896148438379728452572035579132307953627968952758923699975) (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 + (1703050831382217014831633281439584237406604202013251608425980309896148438379728452572035579132307953627968952758923699975 : Int) * 1) * (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) = (2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468 : Int) * 1 * 2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH1)) = N3.frac (2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468) (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468 : Int) * 2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 = (2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468 : Int) * 2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F03LogY ^ 2) * q11EdgeS000G034082F03LogH1)) = q11EdgeS000G034082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 0 5 q11EdgeS000G034082F03LogH1 q11EdgeS000G034082F03LogH0 q11EdgeS000G034082F03LogH1_exact hBridge32
theorem q11EdgeS000G034082F03LogP0_exact : (q11EdgeS000G034082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F03LogP0 := by
  have hBridge1 : q11EdgeS000G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082F03LogP1_exact : (q11EdgeS000G034082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F03LogP1 := by
  have hBridge1 : q11EdgeS000G034082F03LogP1 = N3.frac (2427871217836659244225) (1319707116287168486243521) := rfl
  have hBridge2 : q11EdgeS000G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt4 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge8 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge10 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2427871217836659244225 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1 * 1319707116287168486243521 := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogP0 * (q11EdgeS000G034082F03LogY ^ 2)) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2427871217836659244225 : Int) * 1319707116287168486243521 = (2427871217836659244225 : Int) * 1319707116287168486243521 := rfl
  have hBridge19 : (q11EdgeS000G034082F03LogP0 * (q11EdgeS000G034082F03LogY ^ 2)) = q11EdgeS000G034082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 0 q11EdgeS000G034082F03LogP0 q11EdgeS000G034082F03LogP1 q11EdgeS000G034082F03LogP0_exact hBridge19
theorem q11EdgeS000G034082F03LogP2_exact : (q11EdgeS000G034082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F03LogP2 := by
  have hBridge1 : q11EdgeS000G034082F03LogP2 = N3.frac (5894558650399662884681700634597148195850625) (1741626872778994045655511284682267309817714477441) := rfl
  have hBridge2 : q11EdgeS000G034082F03LogP1 = N3.frac (2427871217836659244225) (1319707116287168486243521) := rfl
  have hBridge3 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt4 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge8 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge10 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge9.trans hBridge8
  have hInt11 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1741626872778994045655511284682267309817714477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2427871217836659244225 : Int) * (2427871217836659244225 : Int) * (1741626872778994045655511284682267309817714477441 : Int) = (5894558650399662884681700634597148195850625 : Int) * 1319707116287168486243521 * 1319707116287168486243521 := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogP1 * (q11EdgeS000G034082F03LogY ^ 2)) = N3.frac (5894558650399662884681700634597148195850625) (1741626872778994045655511284682267309817714477441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1741626872778994045655511284682267309817714477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1741626872778994045655511284682267309817714477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5894558650399662884681700634597148195850625 : Int) * 1741626872778994045655511284682267309817714477441 = (5894558650399662884681700634597148195850625 : Int) * 1741626872778994045655511284682267309817714477441 := rfl
  have hBridge19 : (q11EdgeS000G034082F03LogP1 * (q11EdgeS000G034082F03LogY ^ 2)) = q11EdgeS000G034082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 1 q11EdgeS000G034082F03LogP1 q11EdgeS000G034082F03LogP2 q11EdgeS000G034082F03LogP1_exact hBridge19
theorem q11EdgeS000G034082F03LogP3_exact : (q11EdgeS000G034082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F03LogP3 := by
  have hBridge1 : q11EdgeS000G034082F03LogP3 = N3.frac (14311229289155444049705209120641625477618964165841331193493890625) (2298437377923405490030188177393411429950811916699865590177132771586909761) := rfl
  have hBridge2 : q11EdgeS000G034082F03LogP2 = N3.frac (5894558650399662884681700634597148195850625) (1741626872778994045655511284682267309817714477441) := rfl
  have hBridge3 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt4 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge8 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge10 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge9.trans hBridge8
  have hInt11 : (1741626872778994045655511284682267309817714477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2298437377923405490030188177393411429950811916699865590177132771586909761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5894558650399662884681700634597148195850625 : Int) * (2427871217836659244225 : Int) * (2298437377923405490030188177393411429950811916699865590177132771586909761 : Int) = (14311229289155444049705209120641625477618964165841331193493890625 : Int) * 1741626872778994045655511284682267309817714477441 * 1319707116287168486243521 := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogP2 * (q11EdgeS000G034082F03LogY ^ 2)) = N3.frac (14311229289155444049705209120641625477618964165841331193493890625) (2298437377923405490030188177393411429950811916699865590177132771586909761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2298437377923405490030188177393411429950811916699865590177132771586909761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298437377923405490030188177393411429950811916699865590177132771586909761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14311229289155444049705209120641625477618964165841331193493890625 : Int) * 2298437377923405490030188177393411429950811916699865590177132771586909761 = (14311229289155444049705209120641625477618964165841331193493890625 : Int) * 2298437377923405490030188177393411429950811916699865590177132771586909761 := rfl
  have hBridge19 : (q11EdgeS000G034082F03LogP2 * (q11EdgeS000G034082F03LogY ^ 2)) = q11EdgeS000G034082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 2 q11EdgeS000G034082F03LogP2 q11EdgeS000G034082F03LogP3 q11EdgeS000G034082F03LogP2_exact hBridge19
theorem q11EdgeS000G034082F03LogP4_exact : (q11EdgeS000G034082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F03LogP4 := by
  have hBridge1 : q11EdgeS000G034082F03LogP4 = N3.frac (34745821683001495128128672366142316666126560010780769805168240431400156392467312890625) (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481) := rfl
  have hBridge2 : q11EdgeS000G034082F03LogP3 = N3.frac (14311229289155444049705209120641625477618964165841331193493890625) (2298437377923405490030188177393411429950811916699865590177132771586909761) := rfl
  have hBridge3 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt4 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge8 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge10 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge9.trans hBridge8
  have hInt11 : (2298437377923405490030188177393411429950811916699865590177132771586909761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14311229289155444049705209120641625477618964165841331193493890625 : Int) * (2427871217836659244225 : Int) * (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 : Int) = (34745821683001495128128672366142316666126560010780769805168240431400156392467312890625 : Int) * 2298437377923405490030188177393411429950811916699865590177132771586909761 * 1319707116287168486243521 := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogP3 * (q11EdgeS000G034082F03LogY ^ 2)) = N3.frac (34745821683001495128128672366142316666126560010780769805168240431400156392467312890625) (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34745821683001495128128672366142316666126560010780769805168240431400156392467312890625 : Int) * 3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 = (34745821683001495128128672366142316666126560010780769805168240431400156392467312890625 : Int) * 3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 := rfl
  have hBridge19 : (q11EdgeS000G034082F03LogP3 * (q11EdgeS000G034082F03LogY ^ 2)) = q11EdgeS000G034082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 3 q11EdgeS000G034082F03LogP3 q11EdgeS000G034082F03LogP4 q11EdgeS000G034082F03LogP3_exact hBridge19
theorem q11EdgeS000G034082F03LogP5_exact : (q11EdgeS000G034082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F03LogP5 := by
  have hBridge1 : q11EdgeS000G034082F03LogP5 = N3.frac (84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625) (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601) := rfl
  have hBridge2 : q11EdgeS000G034082F03LogP4 = N3.frac (34745821683001495128128672366142316666126560010780769805168240431400156392467312890625) (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481) := rfl
  have hBridge3 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt4 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge8 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge10 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge9.trans hBridge8
  have hInt11 : (3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34745821683001495128128672366142316666126560010780769805168240431400156392467312890625 : Int) * (2427871217836659244225 : Int) * (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 : Int) = (84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625 : Int) * 3033264163985938310690098339770498257156628858307502513022812005841379082264681519154607697908481 * 1319707116287168486243521 := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogP4 * (q11EdgeS000G034082F03LogY ^ 2)) = N3.frac (84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625) (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625 : Int) * 4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 = (84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625 : Int) * 4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 := rfl
  have hBridge19 : (q11EdgeS000G034082F03LogP4 * (q11EdgeS000G034082F03LogY ^ 2)) = q11EdgeS000G034082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 4 q11EdgeS000G034082F03LogP4 q11EdgeS000G034082F03LogP5 q11EdgeS000G034082F03LogP4_exact hBridge19
theorem q11EdgeS000G034082F03LogP6_exact : (q11EdgeS000G034082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F03LogP6 := by
  have hBridge1 : q11EdgeS000G034082F03LogP6 = N3.frac (204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625) (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121) := rfl
  have hBridge2 : q11EdgeS000G034082F03LogP5 = N3.frac (84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625) (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601) := rfl
  have hBridge3 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hInt4 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge8 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge10 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge9.trans hBridge8
  have hInt11 : (4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84358380404244241098825979153625370519797347070069910063889615503287863252878287386350011126711912587890625 : Int) * (2427871217836659244225 : Int) * (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 : Int) = (204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625 : Int) * 4003020302791091590903302802183205195615772040651926062809201109748959068772169785982542601738186893209169076532137201601 * 1319707116287168486243521 := rfl
  have hBridge15 : (q11EdgeS000G034082F03LogP5 * (q11EdgeS000G034082F03LogY ^ 2)) = N3.frac (204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625) (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625 : Int) * 5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 = (204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625 : Int) * 5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 := rfl
  have hBridge19 : (q11EdgeS000G034082F03LogP5 * (q11EdgeS000G034082F03LogY ^ 2)) = q11EdgeS000G034082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03LogY ^ 2) 5 q11EdgeS000G034082F03LogP5 q11EdgeS000G034082F03LogP6 q11EdgeS000G034082F03LogP5_exact hBridge19
def q11EdgeS000G034082F03LogPositive : QI := ⟨((30507772221 : Rat) / 8589934592), ((1952497422145 : Rat) / 549755813888)⟩
theorem q11EdgeS000G034082F03LogPositive_exact : logPos q11EdgeS000G034082F03LogArgument q11EdgeS000G034082F03LogK = q11EdgeS000G034082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082F03LogArgument q11EdgeS000G034082F03LogK q11EdgeS000G034082F03LogDown q11EdgeS000G034082F03LogUp q11EdgeS000G034082F03LogY q11EdgeS000G034082F03LogH0 q11EdgeS000G034082F03LogP6 q11EdgeS000G034082F03LogPositive
    q11EdgeS000G034082F03LogDown_exact q11EdgeS000G034082F03LogUp_exact q11EdgeS000G034082F03LogY_exact q11EdgeS000G034082F03LogH0_exact q11EdgeS000G034082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F03LogDown = N3.frac (599029247073) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082F03LogUp = N3.frac (1198058494147) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082F03LogY = N3.frac (49273433185) (1148785060961) := rfl
  have hBridge7 : q11EdgeS000G034082F03LogH0 = N3.frac (2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468) (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493) := rfl
  have hBridge8 : q11EdgeS000G034082F03LogP6 = N3.frac (204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625) (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599029247073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599029247072 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148785060961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148785060960 rfl
  have hInt15 : (0 : Int) * 1148785060961 ≤ (49273433185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49273433185 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G034082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49273433185 : Int) * (2775796120665608689510820475194400784799136628373798013135202349365924783097493390138474058583695824947582138989530004409468 : Int) * (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 : Int) = (136773004686799067489966823019021256955911822303862511604903145332936921915689957899967239423479511960918144652799990086822676879395580 : Int) * 1148785060961 * 2774093069834226472495988841912961200561730024171784761526776369056028634659113661685902023004563516993954170036771080709493 := rfl
  have hBridge21 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0) = N3.frac (136773004686799067489966823019021256955911822303862511604903145332936921915689957899967239423479511960918144652799990086822676879395580) (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (136773004686799067489966823019021256955911822303862511604903145332936921915689957899967239423479511960918144652799990086822676879395580 : Int) * (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 : Int) = (273546009373598134979933646038042513911823644607725023209806290665873843831379915799934478846959023921836289305599980173645353758791160 : Int) * 1 * 3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) = N3.frac (273546009373598134979933646038042513911823644607725023209806290665873843831379915799934478846959023921836289305599980173645353758791160) (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6068818239844393840700141628389013441966881729271280036126198318123376020667045090332174183319241365775726347724754475694614733697917750509278620776963373281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49273433185 : Int) * (204811283766780636394908084018981485539444115292261260621700937617597179227901853021341648682749543313754760676729459199462890625 : Int) * (6068818239844393840700141628389013441966881729271280036126198318123376020667045090332174183319241365775726347724754475694614733697917750509278620776963373281 : Int) = (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625 : Int) * 1148785060961 * 5282814380235419514677448429546938485753178096224959511271858138363255132948853728623808661049057551729983362172415843088108325930218529557077121 := rfl
  have hBridge31 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) = N3.frac (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625) (6068818239844393840700141628389013441966881729271280036126198318123376020667045090332174183319241365775726347724754475694614733697917750509278620776963373281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148785060961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49273433185 : Int) * (49273433185 : Int) * (1319707116287168486243521 : Int) = (2427871217836659244225 : Int) * 1148785060961 * 1148785060961 := rfl
  have hBridge36 : (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) = N3.frac (2427871217836659244225) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G034082F03LogY ^ 2) = (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogY) := pow_two q11EdgeS000G034082F03LogY
  have hBridge38 : (q11EdgeS000G034082F03LogY ^ 2) = N3.frac (2427871217836659244225) (1319707116287168486243521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319707116287168486243521 - (2427871217836659244225 : Int) * 1) * (1319707116287168486243521 : Int) = (1317279245069331826999296 : Int) * 1 * 1319707116287168486243521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2)) = N3.frac (1317279245069331826999296) (1319707116287168486243521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6068818239844393840700141628389013441966881729271280036126198318123376020667045090332174183319241365775726347724754475694614733697917750509278620776963373281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319707116287168486243521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6057653407171328106356818915569357180439545890614932507963239134251401298846323693459899876817561080770626024642658664615768243436151055807545988305760813056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317279245069331826999296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625 : Int) * 1319707116287168486243521 * (6057653407171328106356818915569357180439545890614932507963239134251401298846323693459899876817561080770626024642658664615768243436151055807545988305760813056 : Int) = (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625 : Int) * 6068818239844393840700141628389013441966881729271280036126198318123376020667045090332174183319241365775726347724754475694614733697917750509278620776963373281 * (1317279245069331826999296 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))) = N3.frac (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625) (6057653407171328106356818915569357180439545890614932507963239134251401298846323693459899876817561080770626024642658664615768243436151055807545988305760813056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6057653407171328106356818915569357180439545890614932507963239134251401298846323693459899876817561080770626024642658664615768243436151055807545988305760813056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625 : Int) * (3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 : Int) = (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625 : Int) * 1 * 6057653407171328106356818915569357180439545890614932507963239134251401298846323693459899876817561080770626024642658664615768243436151055807545988305760813056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2)))) = N3.frac (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625) (3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G034082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G034082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G034082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G034082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198058494147 : Int) * 549755813888 - (599029247073 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G034082F03LogUp - q11EdgeS000G034082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198058494146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599029247073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198058494146 : Int) = (1 : Int) * 1099511627776 * (599029247073 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G034082F03LogUp - q11EdgeS000G034082F03LogDown) / q11EdgeS000G034082F03LogDown) = N3.frac (1) (1198058494146) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((273546009373598134979933646038042513911823644607725023209806290665873843831379915799934478846959023921836289305599980173645353758791160 : Int) * 3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 - (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625 : Int) * 3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773) * (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) = (60056080119896950798473435676386119389304013067038269285836107999254487664702360367635226003797882032205703452918079022537168172817428504651242995918864936185 : Int) * 3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 * 3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) = N3.frac (60056080119896950798473435676386119389304013067038269285836107999254487664702360367635226003797882032205703452918079022537168172817428504651242995918864936185) (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G034082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((60056080119896950798473435676386119389304013067038269285836107999254487664702360367635226003797882032205703452918079022537168172817428504651242995918864936185 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968) * (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 : Int) = (236977509218617439217458071684274341818288227237255362299116590517038554490196613882079092973235781963583395711050376013937204663622451724051246417953061127527135190654845353 : Int) * 699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) + ((q11EdgeS000G034082F03LogK : Rat) * L2.lo)) = N3.frac (236977509218617439217458071684274341818288227237255362299116590517038554490196613882079092973235781963583395711050376013937204663622451724051246417953061127527135190654845353) (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((273546009373598134979933646038042513911823644607725023209806290665873843831379915799934478846959023921836289305599980173645353758791160 : Int) * 3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 + (10091755106216540809956282752125650499479843296894671972807252710752527690930491842584768105427202884559558691680494392185918329097900390625 : Int) * 3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773) * (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) = (60056080119896955460864294748427973589106644549088800045523711164592939101653112735303019213685113306368568160285811689053283729205837694545511039148845404935 : Int) * 3186836676340999488370584531584956924643334773261807760806708638559844089091431485294066885531570724251096200694132225564456767136402773 * 3028826703585664053178409457784678590219772945307466253981619567125700649423161846729949938408780540385313012321329332307884121718075527903772994152880406528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) = N3.frac (60056080119896955460864294748427973589106644549088800045523711164592939101653112735303019213685113306368568160285811689053283729205837694545511039148845404935) (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198058494146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((60056080119896955460864294748427973589106644549088800045523711164592939101653112735303019213685113306368568160285811689053283729205837694545511039148845404935 : Int) * 1198058494146 + (1 : Int) * 699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968) * (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) = (60056080120480949457774286417612161019146574961330372709653376853275768080000428571100634513233389454259540825295710026082879479942863271286065171676577108743 : Int) * 699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 * 1198058494146 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) + ((q11EdgeS000G034082F03LogUp - q11EdgeS000G034082F03LogDown) / q11EdgeS000G034082F03LogDown)) = N3.frac (60056080120480949457774286417612161019146574961330372709653376853275768080000428571100634513233389454259540825295710026082879479942863271286065171676577108743) (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G034082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((60056080120480949457774286417612161019146574961330372709653376853275768080000428571100634513233389454259540825295710026082879479942863271286065171676577108743 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968) * (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 : Int) = (236977509218673133670010785610958481414394148488364810464583004644946441370942200163235212583022698634862056442484222728690426922796471551460077855668790784441546526432755287 : Int) * 699658968528288396284212584748260754340767550366024704669754120006036850016750386594618435772428304829007305846227075763121232116875446945771561649315373907968 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) + ((q11EdgeS000G034082F03LogUp - q11EdgeS000G034082F03LogDown) / q11EdgeS000G034082F03LogDown)) + ((q11EdgeS000G034082F03LogK : Rat) * L2.hi)) = N3.frac (236977509218673133670010785610958481414394148488364810464583004644946441370942200163235212583022698634862056442484222728690426922796471551460077855668790784441546526432755287) (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904994844288 : Int) * 66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 ≤ (236977509218617439217458071684274341818288227237255362299116590517038554490196613882079092973235781963583395711050376013937204663622451724051246417953061127527135190654845353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27412238548148094157384604043358512392983844326859407079224415210283271064149074216239862215334659907422605158214542150176599086356707981923193705718936686921117458579324928 rfl
  have hInt114 : (236977509218617439217458071684274341818288227237255362299116590517038554490196613882079092973235781963583395711050376013937204663622451724051246417953061127527135190654845353 : Int) * 1099511627776 < ((3904994844288 : Int)+1) * 66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39312440304723647736785449891526584570971801269265690640898315045419400942148074163526452841697763572516598661654220415733857772933934465145169641269300113078882541420675071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) + ((q11EdgeS000G034082F03LogK : Rat) * L2.lo))) = N3.frac (3904994844288) 1099511627776 := root129_rdn_cert (3904994844288 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904994844290 : Int)-1) * 66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 < (236977509218673133670010785610958481414394148488364810464583004644946441370942200163235212583022698634862056442484222728690426922796471551460077855668790784441546526432755287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21924257879604040238157599624910081148447997075808297392825858591635363579271393177040236903974004539562973137931139909808831910648899855679104592253121200917376214040051711 rfl
  have hInt118 : (236977509218673133670010785610958481414394148488364810464583004644946441370942200163235212583022698634862056442484222728690426922796471551460077855668790784441546526432755287 : Int) * 1099511627776 ≤ (3904994844290 : Int) * 66724678852871741894170053934885096963955645596125097720122730255702672006297148379766315057032423479939203819868762565910456859290642447068363346988236800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44800420973267701656012454309975015815507648520316800327296871664067308427025755202726078153058418940376230681937622656101624948641742591389258754735115599082623785959948288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) + ((q11EdgeS000G034082F03LogUp - q11EdgeS000G034082F03LogDown) / q11EdgeS000G034082F03LogDown)) + ((q11EdgeS000G034082F03LogK : Rat) * L2.hi))) = N3.frac (3904994844290) 1099511627776 := root129_rup_cert (3904994844290 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G034082F03LogPositive.lo = N3.frac (30507772221) (8589934592) := rfl
  have hBridge121 : q11EdgeS000G034082F03LogPositive.hi = N3.frac (1952497422145) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904994844288 : Int) * 8589934592 = (30507772221 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) + ((q11EdgeS000G034082F03LogK : Rat) * L2.lo))) = q11EdgeS000G034082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904994844290 : Int) * 549755813888 = (1952497422145 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082F03LogY * q11EdgeS000G034082F03LogP6) / ((1 : Rat) - (q11EdgeS000G034082F03LogY ^ 2))))) + ((q11EdgeS000G034082F03LogUp - q11EdgeS000G034082F03LogDown) / q11EdgeS000G034082F03LogDown)) + ((q11EdgeS000G034082F03LogK : Rat) * L2.hi))) = q11EdgeS000G034082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G034082F03LogValue : QI := ⟨((30507772221 : Rat) / 8589934592), ((1952497422145 : Rat) / 549755813888)⟩
theorem q11EdgeS000G034082F03LogValue_exact : logI q11EdgeS000G034082F03LogArgument = q11EdgeS000G034082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082F03LogArgument q11EdgeS000G034082F03LogK q11EdgeS000G034082F03LogPositive q11EdgeS000G034082F03LogValue q11EdgeS000G034082F03LogK_exact q11EdgeS000G034082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F03LogArgument = N3.frac (54557750031990161008709940302357764457612041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (54557750031990161008709940302357764457612041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54557750031990161008709940302357764457612040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F03LogPositive.lo = N3.frac (30507772221) (8589934592) := rfl
  have hBridge10 : q11EdgeS000G034082F03LogPositive.hi = N3.frac (1952497422145) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G034082F03LogValue.lo = N3.frac (30507772221) (8589934592) := rfl
  have hBridge12 : q11EdgeS000G034082F03LogValue.hi = N3.frac (1952497422145) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30507772221 : Int) * 8589934592 = (30507772221 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS000G034082F03LogPositive.lo = q11EdgeS000G034082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952497422145 : Int) * 549755813888 = (1952497422145 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G034082F03LogPositive.hi = q11EdgeS000G034082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082F03AtanMagnitude : Rat := ((7385933254062836989821 : Rat) / 75762777925000000000)
def q11EdgeS000G034082F03AtanReduced : Rat := ((75762777925000000000 : Rat) / 7385933254062836989821)
def q11EdgeS000G034082F03AtanRatio : Rat := ((75762777925000000000 : Rat) / 7385933254062836989821)
def q11EdgeS000G034082F03AtanDown : Rat := ((11278473879 : Rat) / 1099511627776)
def q11EdgeS000G034082F03AtanUp : Rat := ((1409809235 : Rat) / 137438953472)
def q11EdgeS000G034082F03AtanIndex : Nat := 0
theorem q11EdgeS000G034082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082F03AtanArgument = q11EdgeS000G034082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082F03AtanArgument = N3.frac (7385933254062836989821) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (7385933254062836989821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7385933254062836989821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082F03AtanMagnitude = N3.frac (7385933254062836989821) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7385933254062836989821 : Int) * 75762777925000000000 = (7385933254062836989821 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082F03AtanArgument = q11EdgeS000G034082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082F03AtanMagnitude = q11EdgeS000G034082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G034082F03AtanMagnitude = N3.frac (7385933254062836989821) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (7385933254062836989821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7310170476137836989820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (7385933254062836989821 : Int) = (75762777925000000000 : Int) * 1 * (7385933254062836989821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082F03AtanMagnitude) = N3.frac (75762777925000000000) (7385933254062836989821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082F03AtanReduced = N3.frac (75762777925000000000) (7385933254062836989821) := rfl
  have hInt14 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 7385933254062836989821 = (75762777925000000000 : Int) * 7385933254062836989821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082F03AtanMagnitude) = q11EdgeS000G034082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082F03AtanIndex_exact : atIdx q11EdgeS000G034082F03AtanReduced = q11EdgeS000G034082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G034082F03AtanReduced = N3.frac (75762777925000000000) (7385933254062836989821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7385933254062836989821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7385933254062836989820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 7385933254062836989821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6779831030662836989820 rfl
  have hBridge13 : q11EdgeS000G034082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082F03AtanIndex]
theorem q11EdgeS000G034082F03AtanRatio_exact : (q11EdgeS000G034082F03AtanReduced - (q11EdgeS000G034082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082F03AtanReduced * ((q11EdgeS000G034082F03AtanIndex : Rat) / 4)) = q11EdgeS000G034082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G034082F03AtanReduced = N3.frac (75762777925000000000) (7385933254062836989821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 7385933254062836989821) * (7385933254062836989821 : Int) = (75762777925000000000 : Int) * 7385933254062836989821 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082F03AtanReduced - ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (7385933254062836989821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7385933254062836989821 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082F03AtanReduced * ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082F03AtanReduced * ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (7385933254062836989821 : Int) = (75762777925000000000 : Int) * 7385933254062836989821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F03AtanReduced - ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F03AtanReduced * ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (7385933254062836989821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082F03AtanRatio = N3.frac (75762777925000000000) (7385933254062836989821) := rfl
  have hInt35 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7385933254062836989821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 7385933254062836989821 = (75762777925000000000 : Int) * 7385933254062836989821 := rfl
  have hBridge38 : ((q11EdgeS000G034082F03AtanReduced - ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F03AtanReduced * ((q11EdgeS000G034082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082F03AtanDown_exact : rdn q11EdgeS000G034082F03AtanRatio = q11EdgeS000G034082F03AtanDown := by
  have hBridge1 : q11EdgeS000G034082F03AtanRatio = N3.frac (75762777925000000000) (7385933254062836989821) := rfl
  have hInt2 : 0 < (7385933254062836989821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11278473879 : Int) * 7385933254062836989821 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3163172030468862614341 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((11278473879 : Int)+1) * 7385933254062836989821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4222761223593974375479 rfl
  have hBridge5 : (rdn q11EdgeS000G034082F03AtanRatio) = N3.frac (11278473879) 1099511627776 := root129_rdn_cert (11278473879 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11278473879 : Int) * 1099511627776 = (11278473879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082F03AtanRatio) = q11EdgeS000G034082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082F03AtanUp_exact : rup q11EdgeS000G034082F03AtanRatio = q11EdgeS000G034082F03AtanUp := by
  have hBridge1 : q11EdgeS000G034082F03AtanRatio = N3.frac (75762777925000000000) (7385933254062836989821) := rfl
  have hInt2 : 0 < (7385933254062836989821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11278473880 : Int)-1) * 7385933254062836989821 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3163172030468862614340 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (11278473880 : Int) * 7385933254062836989821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4222761223593974375480 rfl
  have hBridge5 : (rup q11EdgeS000G034082F03AtanRatio) = N3.frac (11278473880) 1099511627776 := root129_rup_cert (11278473880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F03AtanUp = N3.frac (1409809235) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11278473880 : Int) * 137438953472 = (1409809235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082F03AtanRatio) = q11EdgeS000G034082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082F03AtanH0 : Rat := ((994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G034082F03AtanH1 : Rat := ((822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G034082F03AtanH2 : Rat := ((136036999839840885672482500391433366687123846441440247900849644027622470477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G034082F03AtanH3 : Rat := ((16075202449140655604764705673924583750450025377255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G034082F03AtanH4 : Rat := ((13297039180003567354008167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G034082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F03AtanP1 : Rat := ((127203973039285306641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G034082F03AtanP2 : Rat := ((16180850756979223172060304703877398702881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G034082F03AtanP3 : Rat := ((2058268503443484349639919107104155393947228055925095735132721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G034082F03AtanP4 : Rat := ((261819931219635099544808276911349770976489227227269377463213476382503261317700161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G034082F03AtanP5 : Rat := ((33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G034082F03AtanP6 : Rat := ((4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G034082F03AtanH6_exact : hsum (-q11EdgeS000G034082F03AtanDown ^ 2) 6 0 = q11EdgeS000G034082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge8 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (-127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082F03AtanH5_exact : hsum (-q11EdgeS000G034082F03AtanDown ^ 2) 5 1 = q11EdgeS000G034082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge8 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (-127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-127203973039285306641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH6)) = q11EdgeS000G034082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F03AtanDown ^ 2) 5 0 q11EdgeS000G034082F03AtanH6 q11EdgeS000G034082F03AtanH5 q11EdgeS000G034082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9646cdc0c005b821 : q11EdgeS000G034082F03AtanH4 = N3.frac (13297039180003567354008167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanH4_exact : hsum (-q11EdgeS000G034082F03AtanDown ^ 2) 4 2 = q11EdgeS000G034082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge8 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (-127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F03AtanH4 = N3.frac (13297039180003567354008167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9646cdc0c005b821
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-127203973039285306641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-127203973039285306641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH5) = N3.frac (-127203973039285306641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-127203973039285306641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297039180003567354008167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH5)) = N3.frac (13297039180003567354008167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297039180003567354008167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297039180003567354008167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH5)) = q11EdgeS000G034082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F03AtanDown ^ 2) 4 1 q11EdgeS000G034082F03AtanH5 q11EdgeS000G034082F03AtanH4 q11EdgeS000G034082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0e19fe1c4ed66be : q11EdgeS000G034082F03AtanH3 = N3.frac (16075202449140655604764705673924583750450025377255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanH3_exact : hsum (-q11EdgeS000G034082F03AtanDown ^ 2) 3 3 = q11EdgeS000G034082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge8 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (-127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F03AtanH3 = N3.frac (16075202449140655604764705673924583750450025377255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0e19fe1c4ed66be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F03AtanH4 = N3.frac (13297039180003567354008167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9646cdc0c005b821
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-127203973039285306641 : Int) * (13297039180003567354008167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-187937357039499353689640850647066537890370783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH4) = N3.frac (-187937357039499353689640850647066537890370783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-187937357039499353689640850647066537890370783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075202449140655604764705673924583750450025377255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH4)) = N3.frac (16075202449140655604764705673924583750450025377255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075202449140655604764705673924583750450025377255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075202449140655604764705673924583750450025377255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH4)) = q11EdgeS000G034082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F03AtanDown ^ 2) 3 2 q11EdgeS000G034082F03AtanH4 q11EdgeS000G034082F03AtanH3 q11EdgeS000G034082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d3ac40a8603193b : q11EdgeS000G034082F03AtanH2 = N3.frac (136036999839840885672482500391433366687123846441440247900849644027622470477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanH2_exact : hsum (-q11EdgeS000G034082F03AtanDown ^ 2) 2 4 = q11EdgeS000G034082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge8 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (-127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F03AtanH2 = N3.frac (136036999839840885672482500391433366687123846441440247900849644027622470477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d3ac40a8603193b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F03AtanH3 = N3.frac (16075202449140655604764705673924583750450025377255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0e19fe1c4ed66be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-127203973039285306641 : Int) * (16075202449140655604764705673924583750450025377255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2044829618941541086281433154271806318482723596482374902806694381850455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH3) = N3.frac (-2044829618941541086281433154271806318482723596482374902806694381850455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2044829618941541086281433154271806318482723596482374902806694381850455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136036999839840885672482500391433366687123846441440247900849644027622470477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH3)) = N3.frac (136036999839840885672482500391433366687123846441440247900849644027622470477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136036999839840885672482500391433366687123846441440247900849644027622470477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136036999839840885672482500391433366687123846441440247900849644027622470477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH3)) = q11EdgeS000G034082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F03AtanDown ^ 2) 2 3 q11EdgeS000G034082F03AtanH3 q11EdgeS000G034082F03AtanH2 q11EdgeS000G034082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6cd1747fb4321553 : q11EdgeS000G034082F03AtanH1 = N3.frac (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanH1_exact : hsum (-q11EdgeS000G034082F03AtanDown ^ 2) 1 5 = q11EdgeS000G034082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge8 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (-127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F03AtanH1 = N3.frac (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd1747fb4321553
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F03AtanH2 = N3.frac (136036999839840885672482500391433366687123846441440247900849644027622470477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d3ac40a8603193b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-127203973039285306641 : Int) * (136036999839840885672482500391433366687123846441440247900849644027622470477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-17304446859972379598608367905056877930951863550215765988888361584413234818810448147870914537757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH2) = N3.frac (-17304446859972379598608367905056877930951863550215765988888361584413234818810448147870914537757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-17304446859972379598608367905056877930951863550215765988888361584413234818810448147870914537757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH2)) = N3.frac (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH2)) = q11EdgeS000G034082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F03AtanDown ^ 2) 1 4 q11EdgeS000G034082F03AtanH2 q11EdgeS000G034082F03AtanH1 q11EdgeS000G034082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_047593a9067d7241 : q11EdgeS000G034082F03AtanH0 = N3.frac (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanH0_exact : hsum (-q11EdgeS000G034082F03AtanDown ^ 2) 0 6 = q11EdgeS000G034082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge8 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (-127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F03AtanH0 = N3.frac (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_047593a9067d7241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F03AtanH1 = N3.frac (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd1747fb4321553
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-127203973039285306641 : Int) * (822303095488970464583287531771562393488248385516660669131644353926801354721090180414396790726968489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-34866740262899950010925890659084381946204127346801544753792939814562725047625233842836766315437846807120686466236478483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH1) = N3.frac (-34866740262899950010925890659084381946204127346801544753792939814562725047625233842836766315437846807120686466236478483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-34866740262899950010925890659084381946204127346801544753792939814562725047625233842836766315437846807120686466236478483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH1)) = N3.frac (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F03AtanDown ^ 2)) * q11EdgeS000G034082F03AtanH1)) = q11EdgeS000G034082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F03AtanDown ^ 2) 0 5 q11EdgeS000G034082F03AtanH1 q11EdgeS000G034082F03AtanH0 q11EdgeS000G034082F03AtanH1_exact hBridge33
theorem q11EdgeS000G034082F03AtanP0_exact : (q11EdgeS000G034082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82ebf757fbbf7049 : q11EdgeS000G034082F03AtanP1 = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanP1_exact : (q11EdgeS000G034082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G034082F03AtanP1 = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82ebf757fbbf7049
  have hBridge2 : q11EdgeS000G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge10 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (127203973039285306641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03AtanP0 * (q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127203973039285306641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (127203973039285306641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F03AtanP0 * (q11EdgeS000G034082F03AtanDown ^ 2)) = q11EdgeS000G034082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03AtanDown ^ 2) 0 q11EdgeS000G034082F03AtanP0 q11EdgeS000G034082F03AtanP1 q11EdgeS000G034082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b914c713098c0c6f : q11EdgeS000G034082F03AtanP2 = N3.frac (16180850756979223172060304703877398702881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanP2_exact : (q11EdgeS000G034082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G034082F03AtanP2 = N3.frac (16180850756979223172060304703877398702881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b914c713098c0c6f
  have hBridge2 : q11EdgeS000G034082F03AtanP1 = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82ebf757fbbf7049
  have hBridge3 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge10 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127203973039285306641 : Int) * (127203973039285306641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16180850756979223172060304703877398702881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03AtanP1 * (q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (16180850756979223172060304703877398702881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16180850756979223172060304703877398702881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16180850756979223172060304703877398702881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F03AtanP1 * (q11EdgeS000G034082F03AtanDown ^ 2)) = q11EdgeS000G034082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03AtanDown ^ 2) 1 q11EdgeS000G034082F03AtanP1 q11EdgeS000G034082F03AtanP2 q11EdgeS000G034082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e90e635f9356734c : q11EdgeS000G034082F03AtanP3 = N3.frac (2058268503443484349639919107104155393947228055925095735132721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanP3_exact : (q11EdgeS000G034082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G034082F03AtanP3 = N3.frac (2058268503443484349639919107104155393947228055925095735132721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e90e635f9356734c
  have hBridge2 : q11EdgeS000G034082F03AtanP2 = N3.frac (16180850756979223172060304703877398702881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b914c713098c0c6f
  have hBridge3 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge10 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16180850756979223172060304703877398702881 : Int) * (127203973039285306641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2058268503443484349639919107104155393947228055925095735132721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03AtanP2 * (q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (2058268503443484349639919107104155393947228055925095735132721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2058268503443484349639919107104155393947228055925095735132721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2058268503443484349639919107104155393947228055925095735132721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F03AtanP2 * (q11EdgeS000G034082F03AtanDown ^ 2)) = q11EdgeS000G034082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03AtanDown ^ 2) 2 q11EdgeS000G034082F03AtanP2 q11EdgeS000G034082F03AtanP3 q11EdgeS000G034082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afbd2a9ea8f20533 : q11EdgeS000G034082F03AtanP4 = N3.frac (261819931219635099544808276911349770976489227227269377463213476382503261317700161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanP4_exact : (q11EdgeS000G034082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G034082F03AtanP4 = N3.frac (261819931219635099544808276911349770976489227227269377463213476382503261317700161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afbd2a9ea8f20533
  have hBridge2 : q11EdgeS000G034082F03AtanP3 = N3.frac (2058268503443484349639919107104155393947228055925095735132721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e90e635f9356734c
  have hBridge3 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge10 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2058268503443484349639919107104155393947228055925095735132721 : Int) * (127203973039285306641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (261819931219635099544808276911349770976489227227269377463213476382503261317700161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03AtanP3 * (q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (261819931219635099544808276911349770976489227227269377463213476382503261317700161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261819931219635099544808276911349770976489227227269377463213476382503261317700161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (261819931219635099544808276911349770976489227227269377463213476382503261317700161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F03AtanP3 * (q11EdgeS000G034082F03AtanDown ^ 2)) = q11EdgeS000G034082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03AtanDown ^ 2) 3 q11EdgeS000G034082F03AtanP3 q11EdgeS000G034082F03AtanP4 q11EdgeS000G034082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f5e5969114be59fa : q11EdgeS000G034082F03AtanP5 = N3.frac (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanP5_exact : (q11EdgeS000G034082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G034082F03AtanP5 = N3.frac (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5e5969114be59fa
  have hBridge2 : q11EdgeS000G034082F03AtanP4 = N3.frac (261819931219635099544808276911349770976489227227269377463213476382503261317700161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afbd2a9ea8f20533
  have hBridge3 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge10 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (261819931219635099544808276911349770976489227227269377463213476382503261317700161 : Int) * (127203973039285306641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03AtanP4 * (q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F03AtanP4 * (q11EdgeS000G034082F03AtanDown ^ 2)) = q11EdgeS000G034082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03AtanDown ^ 2) 4 q11EdgeS000G034082F03AtanP4 q11EdgeS000G034082F03AtanP5 q11EdgeS000G034082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af2690c13644f6cb : q11EdgeS000G034082F03AtanP6 = N3.frac (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanP6_exact : (q11EdgeS000G034082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G034082F03AtanP6 = N3.frac (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af2690c13644f6cb
  have hBridge2 : q11EdgeS000G034082F03AtanP5 = N3.frac (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5e5969114be59fa
  have hBridge3 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11278473879 : Int) * (11278473879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127203973039285306641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F03AtanDown ^ 2) = (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanDown) := pow_two q11EdgeS000G034082F03AtanDown
  have hBridge10 : (q11EdgeS000G034082F03AtanDown ^ 2) = N3.frac (127203973039285306641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33304535472009996555038998352152212338866735421024940047813819233747598641998927729988057545780069201 : Int) * (127203973039285306641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F03AtanP5 * (q11EdgeS000G034082F03AtanDown ^ 2)) = N3.frac (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F03AtanP5 * (q11EdgeS000G034082F03AtanDown ^ 2)) = q11EdgeS000G034082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F03AtanDown ^ 2) 5 q11EdgeS000G034082F03AtanP5 q11EdgeS000G034082F03AtanP6 q11EdgeS000G034082F03AtanP5_exact hBridge19
def q11EdgeS000G034082F03AtanSeries : QI := ⟨((176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Rat) / (5005 * 2 ^ 520)), ((176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G034082F03AtanShifted : QI := ⟨((176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Rat) / (5005 * 2 ^ 520)), ((176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G034082F03AtanPositive : QI := ⟨((511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G034082F03AtanValue : QI := ⟨((857915373925 : Rat) / 549755813888), ((428957686963 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_36b3e50899ee8772 : q11EdgeS000G034082F03AtanSeries.lo = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7237012c5caf5b5 : q11EdgeS000G034082F03AtanSeries.hi = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanSeries_exact : atser q11EdgeS000G034082F03AtanRatio = q11EdgeS000G034082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082F03AtanRatio q11EdgeS000G034082F03AtanDown q11EdgeS000G034082F03AtanUp q11EdgeS000G034082F03AtanH0 q11EdgeS000G034082F03AtanP6 q11EdgeS000G034082F03AtanSeries
    q11EdgeS000G034082F03AtanDown_exact q11EdgeS000G034082F03AtanUp_exact q11EdgeS000G034082F03AtanH0_exact q11EdgeS000G034082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F03AtanDown = N3.frac (11278473879) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082F03AtanUp = N3.frac (1409809235) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G034082F03AtanH0 = N3.frac (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_047593a9067d7241
  have hBridge7 : q11EdgeS000G034082F03AtanP6 = N3.frac (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af2690c13644f6cb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11278473879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11278473879 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11278473879 : Int) * (994131336323196907067517955330500487234990526111904250895050059328334771751436234698570624246537627256015600523041548471277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (11212284309016540218134591748558538557276613583565579524668884464532024007766000653781942224201298685197610396115622842065010026273483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanH0) = N3.frac (11212284309016540218134591748558538557276613583565579524668884464532024007766000653781942224201298685197610396115622842065010026273483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11278473879 : Int) * (4236469232267480746071248147616275194221264427133123609618308779123517316746786337242675219441633078536059487107484863841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (47780907575315965535700004105817295893300182587772833486758288725500970571532798961785597346553051641371302484931905302218590109239 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanP6) = N3.frac (47780907575315965535700004105817295893300182587772833486758288725500970571532798961785597346553051641371302484931905302218590109239) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (47780907575315965535700004105817295893300182587772833486758288725500970571532798961785597346553051641371302484931905302218590109239 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (47780907575315965535700004105817295893300182587772833486758288725500970571532798961785597346553051641371302484931905302218590109239 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanP6) / (13 : Rat)) = N3.frac (47780907575315965535700004105817295893300182587772833486758288725500970571532798961785597346553051641371302484931905302218590109239) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11212284309016540218134591748558538557276613583565579524668884464532024007766000653781942224201298685197610396115622842065010026273483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (47780907575315965535700004105817295893300182587772833486758288725500970571532798961785597346553051641371302484931905302218590109239 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanH0) - ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanP6) / (13 : Rat))) = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11212284309016540218134591748558538557276613583565579524668884464532024007766000653781942224201298685197610396115622842065010026273483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (47780907575315965535700004105817295893300182587772833486758288725500970571532798961785597346553051641371302484931905302218590109239 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176212659974390871249296376520368276609257069750832607779465428933745317760192380296271259665048785520189366597488202205560085927294765454919808125344878760119 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanH0) + ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanP6) / (13 : Rat))) = N3.frac (176212659974390871249296376520368276609257069750832607779465428933745317760192380296271259665048785520189366597488202205560085927294765454919808125344878760119) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1409809235 : Int) * 1099511627776 - (11278473879 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G034082F03AtanUp - q11EdgeS000G034082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((176212659974390871249296376520368276609257069750832607779465428933745317760192380296271259665048785520189366597488202205560085927294765454919808125344878760119 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanH0) + ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F03AtanUp - q11EdgeS000G034082F03AtanDown)) = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082F03AtanSeries.lo = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36b3e50899ee8772
  have hBridge52 : q11EdgeS000G034082F03AtanSeries.hi = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7237012c5caf5b5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanH0) - ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanP6) / (13 : Rat))) = q11EdgeS000G034082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanH0) + ((q11EdgeS000G034082F03AtanDown * q11EdgeS000G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F03AtanUp - q11EdgeS000G034082F03AtanDown)) = q11EdgeS000G034082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9525a73839518bf0 : q11EdgeS000G034082F03AtanShifted.lo = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acd50fca464ce8c8 : q11EdgeS000G034082F03AtanShifted.hi = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanShifted_exact : atanS q11EdgeS000G034082F03AtanReduced = q11EdgeS000G034082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082F03AtanReduced q11EdgeS000G034082F03AtanRatio q11EdgeS000G034082F03AtanIndex q11EdgeS000G034082F03AtanSeries q11EdgeS000G034082F03AtanShifted
    q11EdgeS000G034082F03AtanIndex_exact q11EdgeS000G034082F03AtanRatio_exact q11EdgeS000G034082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F03AtanSeries.lo = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36b3e50899ee8772
  have hBridge5 : q11EdgeS000G034082F03AtanSeries.hi = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7237012c5caf5b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082F03AtanSeries.lo) = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082F03AtanSeries.hi) = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082F03AtanShifted.lo = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9525a73839518bf0
  have hBridge17 : q11EdgeS000G034082F03AtanShifted.hi = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acd50fca464ce8c8
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082F03AtanSeries.lo) = q11EdgeS000G034082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082F03AtanSeries.hi) = q11EdgeS000G034082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e23a6d13de7a2477 : q11EdgeS000G034082F03AtanPositive.lo = N3.frac (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ef21a8593836950 : q11EdgeS000G034082F03AtanPositive.hi = N3.frac (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F03AtanPositive_exact : atanP q11EdgeS000G034082F03AtanMagnitude = q11EdgeS000G034082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082F03AtanMagnitude q11EdgeS000G034082F03AtanReduced q11EdgeS000G034082F03AtanShifted q11EdgeS000G034082F03AtanPositive
    q11EdgeS000G034082F03AtanReduced_exact q11EdgeS000G034082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F03AtanMagnitude = N3.frac (7385933254062836989821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (7385933254062836989821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7310170476137836989820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082F03AtanShifted.lo = N3.frac (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9525a73839518bf0
  have hBridge24 : q11EdgeS000G034082F03AtanShifted.hi = N3.frac (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acd50fca464ce8c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (176212659990015222743627917638433170744371867111104341483503609543795398343117365849064186593750917566022143913143135995822726074886482573194645993302861090999 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F03AtanShifted.hi) = N3.frac (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (176212659974390871249296339729069443615963607261829446300147591092604725175110595492388941029301445439934166022578245359710322071391852057352725417030494646089 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F03AtanShifted.lo) = N3.frac (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082F03AtanPositive.lo = N3.frac (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23a6d13de7a2477
  have hBridge46 : q11EdgeS000G034082F03AtanPositive.hi = N3.frac (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef21a8593836950
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F03AtanShifted.hi) = q11EdgeS000G034082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F03AtanShifted.lo) = q11EdgeS000G034082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082F03AtanValue_exact : atanI q11EdgeS000G034082F03AtanArgument = q11EdgeS000G034082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082F03AtanArgument q11EdgeS000G034082F03AtanMagnitude q11EdgeS000G034082F03AtanPositive q11EdgeS000G034082F03AtanValue
    q11EdgeS000G034082F03AtanMagnitude_exact q11EdgeS000G034082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F03AtanArgument = N3.frac (7385933254062836989821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (7385933254062836989821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7385933254062836989821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F03AtanPositive.lo = N3.frac (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23a6d13de7a2477
  have hBridge10 : q11EdgeS000G034082F03AtanPositive.hi = N3.frac (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef21a8593836950
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1715830747850 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 988438232108682244560861811715769856655832850614605688984427027397214387871561940338477492547421639032311931999536606619721874255980695403887267524540408901416527748661248 rfl
  have hInt13 : (511336187537960059449388089202414580423637014217408284399850336549200489183162521591643520403564903548835621091539509750537025798426865627664440227344842882968049434938531173 : Int) * 1099511627776 < ((1715830747850 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326677961618295118943759426840726905280230035958296179738293038919025778632236361003476858749275584491771445149169226501402925505987147149234298344171997191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G034082F03AtanPositive.lo) = N3.frac (1715830747850) 1099511627776 := root129_rdn_cert (1715830747850 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1715830747852 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 988440033474537149115995584569102791502550168784954499308607130834097311965452157150278208164856315765869326703108923626554656934596783093077598065975487319828135344603135 rfl
  have hInt17 : (511336187538258070305639373966356306749380103771198964862009299326228263652596401336931117194769597218694010095185241500172070355994090793070312752581331624854471258993107611 : Int) * 1099511627776 ≤ (1715830747852 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326677959816929264039204293067873572345383318640125830927968858815588895708142470786665058033658149815037887754465654184396092723308531061545108013630562112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G034082F03AtanPositive.hi) = N3.frac (1715830747852) 1099511627776 := root129_rup_cert (1715830747852 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082F03AtanValue.lo = N3.frac (857915373925) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G034082F03AtanValue.hi = N3.frac (428957686963) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715830747850 : Int) * 549755813888 = (857915373925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082F03AtanPositive.lo) = q11EdgeS000G034082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715830747852 : Int) * 274877906944 = (428957686963 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082F03AtanPositive.hi) = q11EdgeS000G034082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082F03 : EV := ⟨⟨((5140472792139 : Rat) / 1099511627776), ((2570236396073 : Rat) / 549755813888)⟩, ⟨((30507772221 : Rat) / 17179869184), ((1952497422145 : Rat) / 1099511627776)⟩, ⟨((857915373925 : Rat) / 549755813888), ((428957686963 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G034082F03AtU_exact : edge q11EdgeS000G034082F03U q11EdgeS000G034082Y = q11EdgeS000G034082F03 := by
  refine q11Edge082_exact q11EdgeS000G034082F03U q11EdgeS000G034082Y q11EdgeS000G034082F03LogArgument q11EdgeS000G034082F03AtanArgument q11EdgeS000G034082F03LogValue q11EdgeS000G034082F03AtanValue q11EdgeS000G034082F03
    q11EdgeS000G034082F03LogArgument_exact q11EdgeS000G034082F03AtanArgument_exact q11EdgeS000G034082F03LogValue_exact q11EdgeS000G034082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F03U = N3.frac (7385933254062836989821) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (7385933254062836989821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7385933254062836989821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082F03LogValue.lo = N3.frac (30507772221) (8589934592) := rfl
  have hBridge25 : q11EdgeS000G034082F03LogValue.hi = N3.frac (1952497422145) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (30507772221 : Int) * (17179869184 : Int) = (30507772221 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.lo) = N3.frac (30507772221) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952497422145 : Int) * (1099511627776 : Int) = (1952497422145 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.hi) = N3.frac (1952497422145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082F03AtanValue.lo = N3.frac (857915373925) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G034082F03AtanValue.hi = N3.frac (428957686963) (274877906944) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((30507772221 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (13327903037 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.lo) - (1 : Rat)) = N3.frac (13327903037) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21489880041132896292626759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7385933254062836989821 : Int) * (13327903037 : Int) * (21489880041132896292626759680000 : Int) = (98439002247903377705471243986377 : Int) * 1250875650505354645000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.lo) - (1 : Rat))) = N3.frac (98439002247903377705471243986377) (21489880041132896292626759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (857915373925 : Int) * (2148988004113289629262675968 : Int) = (203118912353509720642578125 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.lo) = N3.frac (203118912353509720642578125) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21489880041132896292626759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21489880041132896292626759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((98439002247903377705471243986377 : Int) * 2148988004113289629262675968 + (203118912353509720642578125 : Int) * 21489880041132896292626759680000) * (21489880041132896292626759680000 : Int) = (100470191371438474911897025236377 : Int) * 21489880041132896292626759680000 * 2148988004113289629262675968 := rfl
  have hBridge57 : ((q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.lo)) = N3.frac (100470191371438474911897025236377) (21489880041132896292626759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952497422145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852985794369 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.hi) - (1 : Rat)) = N3.frac (852985794369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7385933254062836989821 : Int) * (852985794369 : Int) * (1375352322632505362728112619520000 : Int) = (6300096143873202106404222452117949 : Int) * 1250875650505354645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.hi) - (1 : Rat))) = N3.frac (6300096143873202106404222452117949) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (428957686963 : Int) * (1074494002056644814631337984 : Int) = (101559456176873239661796875 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.hi) = N3.frac (101559456176873239661796875) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6300096143873202106404222452117949 : Int) * 1074494002056644814631337984 + (101559456176873239661796875 : Int) * 1375352322632505362728112619520000) * (1375352322632505362728112619520000 : Int) = (6430092247779599853171322452117949 : Int) * 1375352322632505362728112619520000 * 1074494002056644814631337984 := rfl
  have hBridge77 : ((q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.hi)) = N3.frac (6430092247779599853171322452117949) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21489880041132896292626759680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5140472792139 : Int) * 21489880041132896292626759680000 ≤ (100470191371438474911897025236377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1959810891835474903280283287552 rfl
  have hInt80 : (100470191371438474911897025236377 : Int) * 1099511627776 < ((5140472792139 : Int)+1) * 21489880041132896292626759680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19530069149297421389346476392447 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.lo))) = N3.frac (5140472792139) 1099511627776 := root129_rdn_cert (5140472792139 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375352322632505362728112619520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5140472792146 : Int)-1) * 1375352322632505362728112619520000 < (6430092247779599853171322452117949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160837566664253380797494066151423 rfl
  have hInt84 : (6430092247779599853171322452117949 : Int) * 1099511627776 ≤ (5140472792146 : Int) * 1375352322632505362728112619520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1214514755968251981930618553368576 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.hi))) = N3.frac (5140472792146) 1099511627776 := root129_rup_cert (5140472792146 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082F03.g.lo = N3.frac (5140472792139) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5140472792139 : Int) * 1099511627776 = (5140472792139 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.lo))) = q11EdgeS000G034082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082F03.g.hi = N3.frac (2570236396073) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5140472792146 : Int) * 549755813888 = (2570236396073 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F03AtanValue.hi))) = q11EdgeS000G034082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082F03.l.lo = N3.frac (30507772221) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30507772221 : Int) * 17179869184 = (30507772221 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.lo) = q11EdgeS000G034082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082F03.l.hi = N3.frac (1952497422145) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952497422145 : Int) * 1099511627776 = (1952497422145 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F03LogValue.hi) = q11EdgeS000G034082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082F03.a.lo = N3.frac (857915373925) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857915373925 : Int) * 549755813888 = (857915373925 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G034082F03AtanValue.lo = q11EdgeS000G034082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082F03.a.hi = N3.frac (428957686963) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428957686963 : Int) * 274877906944 = (428957686963 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G034082F03AtanValue.hi = q11EdgeS000G034082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082F03_exact : edge (q11EdgeS000G034082X + frequencyEdge 3) q11EdgeS000G034082Y = q11EdgeS000G034082F03 := by
  rw [q11EdgeS000G034082F03U_exact]
  exact q11EdgeS000G034082F03AtU_exact

end Li2Lean.P0.Q11Data
end
