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
def q11EdgeS000G034082P08U : Rat := ((1444273914162402426071 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082P08LogArgument : Rat := ((2091667137648899438421317171781746620497041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082P08AtanArgument : Rat := ((1444273914162402426071 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082P08U_exact : q11EdgeS000G034082X - pinnedEdge 8 = q11EdgeS000G034082P08U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (40 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (1444273914162402426071 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 8) = N3.frac (1444273914162402426071) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P08U = N3.frac (1444273914162402426071) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1444273914162402426071 : Int) * 1250875650505354645000 = (1444273914162402426071 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 8) = q11EdgeS000G034082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P08LogArgument_exact : q11EdgeS000G034082P08U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P08LogArgument := by
  have hBridge1 : q11EdgeS000G034082P08U = N3.frac (1444273914162402426071) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1444273914162402426071 : Int) * (1444273914162402426071 : Int) * (1564689893027194140345171817223076025000000 : Int) = (2085927139129986571115692171781746620497041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082P08U * q11EdgeS000G034082P08U) = N3.frac (2085927139129986571115692171781746620497041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08U ^ 2) = (q11EdgeS000G034082P08U * q11EdgeS000G034082P08U) := pow_two q11EdgeS000G034082P08U
  have hBridge8 : (q11EdgeS000G034082P08U ^ 2) = N3.frac (2085927139129986571115692171781746620497041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2085927139129986571115692171781746620497041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (2091667137648899438421317171781746620497041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P08U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (2091667137648899438421317171781746620497041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P08LogArgument = N3.frac (2091667137648899438421317171781746620497041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2091667137648899438421317171781746620497041 : Int) * 1564689893027194140345171817223076025000000 = (2091667137648899438421317171781746620497041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082P08U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P08AtanArgument_exact : q11EdgeS000G034082P08U / q11EdgeS000G034082Y = q11EdgeS000G034082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P08U = N3.frac (1444273914162402426071) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1444273914162402426071 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (1444273914162402426071 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P08U / q11EdgeS000G034082Y) = N3.frac (1444273914162402426071) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P08AtanArgument = N3.frac (1444273914162402426071) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1444273914162402426071 : Int) * 75762777925000000000 = (1444273914162402426071 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P08U / q11EdgeS000G034082Y) = q11EdgeS000G034082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P08LogK : Int := 1
def q11EdgeS000G034082P08LogDown : Rat := ((734909949099 : Rat) / 1099511627776)
def q11EdgeS000G034082P08LogUp : Rat := ((183727487275 : Rat) / 274877906944)
def q11EdgeS000G034082P08LogY : Rat := ((-364601678677 : Rat) / 1834421576875)
theorem q11EdgeS000G034082P08LogK_exact : logRed q11EdgeS000G034082P08LogArgument = q11EdgeS000G034082P08LogK := by
  have hBridge1 : q11EdgeS000G034082P08LogArgument = N3.frac (2091667137648899438421317171781746620497041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (678827690191458053011255750795520925760561 : Int) * 2091667137648899438421317171781746620497041 + (-907452382754608594569949811029216228505551 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P08LogArgument.num = (2091667137648899438421317171781746620497041 : Int) ∧ q11EdgeS000G034082P08LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (678827690191458053011255750795520925760561) (-907452382754608594569949811029216228505551) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2091667137648899438421317171781746620497041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2091667137648899438421317171781746620497041 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2091667137648899438421317171781746620497041 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2091667137648899438421317171781746620497041 : Int) * 1 * (1564689893027194140345171817223076025000000 : Int) = (2091667137648899438421317171781746620497041 : Int) * 1564689893027194140345171817223076025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P08LogArgument / pow2z (0 : Int)) = N3.frac (2091667137648899438421317171781746620497041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt41 : (4 : Int) * 1564689893027194140345171817223076025000000 < (2091667137648899438421317171781746620497041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16241840837921753883264246452935761491122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2091667137648899438421317171781746620497041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G034082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G034082P08LogDown_exact : rdn (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK) = q11EdgeS000G034082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogArgument = N3.frac (2091667137648899438421317171781746620497041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129379786054388280690343634446152050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2091667137648899438421317171781746620497041 : Int) * 1 * (3129379786054388280690343634446152050000000 : Int) = (2091667137648899438421317171781746620497041 : Int) * 1564689893027194140345171817223076025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK) = N3.frac (2091667137648899438421317171781746620497041) (3129379786054388280690343634446152050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129379786054388280690343634446152050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734909949099 : Int) * 3129379786054388280690343634446152050000000 ≤ (2091667137648899438421317171781746620497041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238073705832154272088574785173973151410816 rfl
  have hInt18 : (2091667137648899438421317171781746620497041 : Int) * 1099511627776 < ((734909949099 : Int)+1) * 3129379786054388280690343634446152050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891306080222234008601768849272178898589183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK)) = N3.frac (734909949099) 1099511627776 := root129_rdn_cert (734909949099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P08LogDown = N3.frac (734909949099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734909949099 : Int) * 1099511627776 = (734909949099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK)) = q11EdgeS000G034082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P08LogUp_exact : rup (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK) = q11EdgeS000G034082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogArgument = N3.frac (2091667137648899438421317171781746620497041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129379786054388280690343634446152050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2091667137648899438421317171781746620497041 : Int) * 1 * (3129379786054388280690343634446152050000000 : Int) = (2091667137648899438421317171781746620497041 : Int) * 1564689893027194140345171817223076025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK) = N3.frac (2091667137648899438421317171781746620497041) (3129379786054388280690343634446152050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129379786054388280690343634446152050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734909949100 : Int)-1) * 3129379786054388280690343634446152050000000 < (2091667137648899438421317171781746620497041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238073705832154272088574785173973151410815 rfl
  have hInt18 : (2091667137648899438421317171781746620497041 : Int) * 1099511627776 ≤ (734909949100 : Int) * 3129379786054388280690343634446152050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1891306080222234008601768849272178898589184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK)) = N3.frac (734909949100) 1099511627776 := root129_rup_cert (734909949100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P08LogUp = N3.frac (183727487275) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734909949100 : Int) * 274877906944 = (183727487275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P08LogArgument / pow2z q11EdgeS000G034082P08LogK)) = q11EdgeS000G034082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P08LogY_exact : logCoordinate q11EdgeS000G034082P08LogDown = q11EdgeS000G034082P08LogY := by
  have hBridge1 : q11EdgeS000G034082P08LogDown = N3.frac (734909949099) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734909949099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364601678677 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P08LogDown - (1 : Rat)) = N3.frac (-364601678677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734909949099 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834421576875 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P08LogDown + (1 : Rat)) = N3.frac (1834421576875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364601678677 : Int) * 1099511627776 * (1834421576875 : Int) = (-364601678677 : Int) * 1099511627776 * (1834421576875 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P08LogDown - (1 : Rat)) / (q11EdgeS000G034082P08LogDown + (1 : Rat))) = N3.frac (-364601678677) (1834421576875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P08LogDown = ((q11EdgeS000G034082P08LogDown - (1 : Rat)) / (q11EdgeS000G034082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P08LogDown = N3.frac (-364601678677) (1834421576875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt23 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364601678677 : Int) * 1834421576875 = (-364601678677 : Int) * 1834421576875 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P08LogDown = q11EdgeS000G034082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P08LogH0 : Rat := ((303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012 : Rat) / 299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125)
def q11EdgeS000G034082P08LogH1 : Rat := ((30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103 : Rat) / 88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125)
def q11EdgeS000G034082P08LogH2 : Rat := ((5435265643764714696335646655462305654381518170989724445017181583639351556832 : Rat) / 26407551458043059175662475428334924147722708080597724620942890644073486328125)
def q11EdgeS000G034082P08LogH3 : Rat := ((1156625903854040833486119040229967414501492982949183 : Rat) / 7847473082236602531376465311349912302827911376953125)
def q11EdgeS000G034082P08LogH4 : Rat := ((38212537195596954090654836 : Rat) / 333145149648751591941796875)
def q11EdgeS000G034082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P08LogP1 : Rat := ((132934384094086356470329 : Rat) / 3365102521704561534765625)
def q11EdgeS000G034082P08LogP2 : Rat := ((17671550474474079689227442258533819683457368241 : Rat) / 11323914981582399035175274619552543005523681640625)
def q11EdgeS000G034082P08LogP3 : Rat := ((2349156678311771304779141310055703986247990924170028681046640343421289 : Rat) / 38106134860090994481475433518520814065977933738236254864275455474853515625)
def q11EdgeS000G034082P08LogP4 : Rat := ((312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081 : Rat) / 128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625)
def q11EdgeS000G034082P08LogP5 : Rat := ((41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649 : Rat) / 431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625)
def q11EdgeS000G034082P08LogP6 : Rat := ((5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521 : Rat) / 1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625)
theorem q11EdgeS000G034082P08LogH6_exact : hsum (q11EdgeS000G034082P08LogY ^ 2) 6 0 = q11EdgeS000G034082P08LogH6 := by
  have hBridge1 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt2 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge6 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge8 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P08LogH5_exact : hsum (q11EdgeS000G034082P08LogY ^ 2) 5 1 = q11EdgeS000G034082P08LogH5 := by
  have hBridge1 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt2 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge6 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge8 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132934384094086356470329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365102521704561534765625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH6)) = q11EdgeS000G034082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 5 0 q11EdgeS000G034082P08LogH6 q11EdgeS000G034082P08LogH5 q11EdgeS000G034082P08LogH6_exact hBridge32
theorem q11EdgeS000G034082P08LogH4_exact : hsum (q11EdgeS000G034082P08LogY ^ 2) 4 2 = q11EdgeS000G034082P08LogH4 := by
  have hBridge1 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt2 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge6 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge8 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogH4 = N3.frac (38212537195596954090654836) (333145149648751591941796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37016127738750176882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132934384094086356470329 : Int) * (1 : Int) * (37016127738750176882421875 : Int) = (132934384094086356470329 : Int) * 3365102521704561534765625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH5) = N3.frac (132934384094086356470329) (37016127738750176882421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37016127738750176882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333145149648751591941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37016127738750176882421875 + (132934384094086356470329 : Int) * 9) * (333145149648751591941796875 : Int) = (38212537195596954090654836 : Int) * 9 * 37016127738750176882421875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH5)) = N3.frac (38212537195596954090654836) (333145149648751591941796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333145149648751591941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333145149648751591941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38212537195596954090654836 : Int) * 333145149648751591941796875 = (38212537195596954090654836 : Int) * 333145149648751591941796875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH5)) = q11EdgeS000G034082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 4 1 q11EdgeS000G034082P08LogH5 q11EdgeS000G034082P08LogH4 q11EdgeS000G034082P08LogH5_exact hBridge32
theorem q11EdgeS000G034082P08LogH3_exact : hsum (q11EdgeS000G034082P08LogY ^ 2) 3 3 = q11EdgeS000G034082P08LogH3 := by
  have hBridge1 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt2 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge6 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge8 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogH3 = N3.frac (1156625903854040833486119040229967414501492982949183) (7847473082236602531376465311349912302827911376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P08LogH4 = N3.frac (38212537195596954090654836) (333145149648751591941796875) := rfl
  have hInt19 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333145149648751591941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1121067583176657504482352187335701757546844482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132934384094086356470329 : Int) * (38212537195596954090654836 : Int) * (1121067583176657504482352187335701757546844482421875 : Int) = (5079760096769047000538121842037950993521214361044 : Int) * 3365102521704561534765625 * 333145149648751591941796875 := rfl
  have hBridge23 : ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH4) = N3.frac (5079760096769047000538121842037950993521214361044) (1121067583176657504482352187335701757546844482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121067583176657504482352187335701757546844482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7847473082236602531376465311349912302827911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1121067583176657504482352187335701757546844482421875 + (5079760096769047000538121842037950993521214361044 : Int) * 7) * (7847473082236602531376465311349912302827911376953125 : Int) = (1156625903854040833486119040229967414501492982949183 : Int) * 7 * 1121067583176657504482352187335701757546844482421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH4)) = N3.frac (1156625903854040833486119040229967414501492982949183) (7847473082236602531376465311349912302827911376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7847473082236602531376465311349912302827911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7847473082236602531376465311349912302827911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1156625903854040833486119040229967414501492982949183 : Int) * 7847473082236602531376465311349912302827911376953125 = (1156625903854040833486119040229967414501492982949183 : Int) * 7847473082236602531376465311349912302827911376953125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH4)) = q11EdgeS000G034082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 3 2 q11EdgeS000G034082P08LogH4 q11EdgeS000G034082P08LogH3 q11EdgeS000G034082P08LogH4_exact hBridge32
theorem q11EdgeS000G034082P08LogH2_exact : hsum (q11EdgeS000G034082P08LogY ^ 2) 2 4 = q11EdgeS000G034082P08LogH2 := by
  have hBridge1 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt2 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge6 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge8 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogH2 = N3.frac (5435265643764714696335646655462305654381518170989724445017181583639351556832) (26407551458043059175662475428334924147722708080597724620942890644073486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P08LogH3 = N3.frac (1156625903854040833486119040229967414501492982949183) (7847473082236602531376465311349912302827911376953125) := rfl
  have hInt19 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7847473082236602531376465311349912302827911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132934384094086356470329 : Int) * (1156625903854040833486119040229967414501492982949183 : Int) * (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) = (153755352156102861203151569795320824836976554870179520828603454824654291207 : Int) * 3365102521704561534765625 * 7847473082236602531376465311349912302827911376953125 := rfl
  have hBridge23 : ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH3) = N3.frac (153755352156102861203151569795320824836976554870179520828603454824654291207) (26407551458043059175662475428334924147722708080597724620942890644073486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26407551458043059175662475428334924147722708080597724620942890644073486328125 + (153755352156102861203151569795320824836976554870179520828603454824654291207 : Int) * 5) * (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) = (5435265643764714696335646655462305654381518170989724445017181583639351556832 : Int) * 5 * 26407551458043059175662475428334924147722708080597724620942890644073486328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH3)) = N3.frac (5435265643764714696335646655462305654381518170989724445017181583639351556832) (26407551458043059175662475428334924147722708080597724620942890644073486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5435265643764714696335646655462305654381518170989724445017181583639351556832 : Int) * 26407551458043059175662475428334924147722708080597724620942890644073486328125 = (5435265643764714696335646655462305654381518170989724445017181583639351556832 : Int) * 26407551458043059175662475428334924147722708080597724620942890644073486328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH3)) = q11EdgeS000G034082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 2 3 q11EdgeS000G034082P08LogH3 q11EdgeS000G034082P08LogH2 q11EdgeS000G034082P08LogH3_exact hBridge32
theorem q11EdgeS000G034082P08LogH1_exact : hsum (q11EdgeS000G034082P08LogY ^ 2) 1 5 = q11EdgeS000G034082P08LogH1 := by
  have hBridge1 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt2 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge6 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge8 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogH1 = N3.frac (30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103) (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P08LogH2 = N3.frac (5435265643764714696335646655462305654381518170989724445017181583639351556832) (26407551458043059175662475428334924147722708080597724620942890644073486328125) := rfl
  have hInt19 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26407551458043059175662475428334924147722708080597724620942890644073486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132934384094086356470329 : Int) * (5435265643764714696335646655462305654381518170989724445017181583639351556832 : Int) * (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) = (722533690741610129963305427509623882513808209241208924003914049556456758462324714724762362565237728 : Int) * 3365102521704561534765625 * 26407551458043059175662475428334924147722708080597724620942890644073486328125 := rfl
  have hBridge23 : ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH2) = N3.frac (722533690741610129963305427509623882513808209241208924003914049556456758462324714724762362565237728) (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 + (722533690741610129963305427509623882513808209241208924003914049556456758462324714724762362565237728 : Int) * 3) * (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) = (30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103 : Int) * 3 * 88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH2)) = N3.frac (30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103) (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103 : Int) * 88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 = (30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103 : Int) * 88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH2)) = q11EdgeS000G034082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 1 4 q11EdgeS000G034082P08LogH2 q11EdgeS000G034082P08LogH1 q11EdgeS000G034082P08LogH2_exact hBridge32
theorem q11EdgeS000G034082P08LogH0_exact : hsum (q11EdgeS000G034082P08LogY ^ 2) 0 6 = q11EdgeS000G034082P08LogH0 := by
  have hBridge1 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt2 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge6 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge8 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P08LogH0 = N3.frac (303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012) (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P08LogH1 = N3.frac (30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103) (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125) := rfl
  have hInt19 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132934384094086356470329 : Int) * (30343906358576166511048310062480342021592809990600727064436919907372365766303836344246609133805472103 : Int) * (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) = (4033748502785953402582916281593364831461503220751211032752791645256578847204363974424447898241646072550726262324520556731887 : Int) * 3365102521704561534765625 * 88864118003503669143255013904912154417237005344078554421299017573447727023524534888565540313720703125 := rfl
  have hBridge23 : ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH1) = N3.frac (4033748502785953402582916281593364831461503220751211032752791645256578847204363974424447898241646072550726262324520556731887) (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 + (4033748502785953402582916281593364831461503220751211032752791645256578847204363974424447898241646072550726262324520556731887 : Int) * 1) * (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) = (303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012 : Int) * 1 * 299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH1)) = N3.frac (303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012) (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012 : Int) * 299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 = (303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012 : Int) * 299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P08LogY ^ 2) * q11EdgeS000G034082P08LogH1)) = q11EdgeS000G034082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 0 5 q11EdgeS000G034082P08LogH1 q11EdgeS000G034082P08LogH0 q11EdgeS000G034082P08LogH1_exact hBridge32
theorem q11EdgeS000G034082P08LogP0_exact : (q11EdgeS000G034082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P08LogP0 := by
  have hBridge1 : q11EdgeS000G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P08LogP1_exact : (q11EdgeS000G034082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P08LogP1 := by
  have hBridge1 : q11EdgeS000G034082P08LogP1 = N3.frac (132934384094086356470329) (3365102521704561534765625) := rfl
  have hBridge2 : q11EdgeS000G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt4 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge8 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge10 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132934384094086356470329 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1 * 3365102521704561534765625 := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogP0 * (q11EdgeS000G034082P08LogY ^ 2)) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132934384094086356470329 : Int) * 3365102521704561534765625 = (132934384094086356470329 : Int) * 3365102521704561534765625 := rfl
  have hBridge19 : (q11EdgeS000G034082P08LogP0 * (q11EdgeS000G034082P08LogY ^ 2)) = q11EdgeS000G034082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 0 q11EdgeS000G034082P08LogP0 q11EdgeS000G034082P08LogP1 q11EdgeS000G034082P08LogP0_exact hBridge19
theorem q11EdgeS000G034082P08LogP2_exact : (q11EdgeS000G034082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P08LogP2 := by
  have hBridge1 : q11EdgeS000G034082P08LogP2 = N3.frac (17671550474474079689227442258533819683457368241) (11323914981582399035175274619552543005523681640625) := rfl
  have hBridge2 : q11EdgeS000G034082P08LogP1 = N3.frac (132934384094086356470329) (3365102521704561534765625) := rfl
  have hBridge3 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt4 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge8 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge10 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge9.trans hBridge8
  have hInt11 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11323914981582399035175274619552543005523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132934384094086356470329 : Int) * (132934384094086356470329 : Int) * (11323914981582399035175274619552543005523681640625 : Int) = (17671550474474079689227442258533819683457368241 : Int) * 3365102521704561534765625 * 3365102521704561534765625 := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogP1 * (q11EdgeS000G034082P08LogY ^ 2)) = N3.frac (17671550474474079689227442258533819683457368241) (11323914981582399035175274619552543005523681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11323914981582399035175274619552543005523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11323914981582399035175274619552543005523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17671550474474079689227442258533819683457368241 : Int) * 11323914981582399035175274619552543005523681640625 = (17671550474474079689227442258533819683457368241 : Int) * 11323914981582399035175274619552543005523681640625 := rfl
  have hBridge19 : (q11EdgeS000G034082P08LogP1 * (q11EdgeS000G034082P08LogY ^ 2)) = q11EdgeS000G034082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 1 q11EdgeS000G034082P08LogP1 q11EdgeS000G034082P08LogP2 q11EdgeS000G034082P08LogP1_exact hBridge19
theorem q11EdgeS000G034082P08LogP3_exact : (q11EdgeS000G034082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P08LogP3 := by
  have hBridge1 : q11EdgeS000G034082P08LogP3 = N3.frac (2349156678311771304779141310055703986247990924170028681046640343421289) (38106134860090994481475433518520814065977933738236254864275455474853515625) := rfl
  have hBridge2 : q11EdgeS000G034082P08LogP2 = N3.frac (17671550474474079689227442258533819683457368241) (11323914981582399035175274619552543005523681640625) := rfl
  have hBridge3 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt4 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge8 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge10 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge9.trans hBridge8
  have hInt11 : (11323914981582399035175274619552543005523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38106134860090994481475433518520814065977933738236254864275455474853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17671550474474079689227442258533819683457368241 : Int) * (132934384094086356470329 : Int) * (38106134860090994481475433518520814065977933738236254864275455474853515625 : Int) = (2349156678311771304779141310055703986247990924170028681046640343421289 : Int) * 11323914981582399035175274619552543005523681640625 * 3365102521704561534765625 := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogP2 * (q11EdgeS000G034082P08LogY ^ 2)) = N3.frac (2349156678311771304779141310055703986247990924170028681046640343421289) (38106134860090994481475433518520814065977933738236254864275455474853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38106134860090994481475433518520814065977933738236254864275455474853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38106134860090994481475433518520814065977933738236254864275455474853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2349156678311771304779141310055703986247990924170028681046640343421289 : Int) * 38106134860090994481475433518520814065977933738236254864275455474853515625 = (2349156678311771304779141310055703986247990924170028681046640343421289 : Int) * 38106134860090994481475433518520814065977933738236254864275455474853515625 := rfl
  have hBridge19 : (q11EdgeS000G034082P08LogP2 * (q11EdgeS000G034082P08LogY ^ 2)) = q11EdgeS000G034082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 2 q11EdgeS000G034082P08LogP2 q11EdgeS000G034082P08LogP3 q11EdgeS000G034082P08LogP2_exact hBridge19
theorem q11EdgeS000G034082P08LogP4_exact : (q11EdgeS000G034082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P08LogP4 := by
  have hBridge1 : q11EdgeS000G034082P08LogP4 = N3.frac (312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081) (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625) := rfl
  have hBridge2 : q11EdgeS000G034082P08LogP3 = N3.frac (2349156678311771304779141310055703986247990924170028681046640343421289) (38106134860090994481475433518520814065977933738236254864275455474853515625) := rfl
  have hBridge3 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt4 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge8 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge10 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge9.trans hBridge8
  have hInt11 : (38106134860090994481475433518520814065977933738236254864275455474853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2349156678311771304779141310055703986247990924170028681046640343421289 : Int) * (132934384094086356470329 : Int) * (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 : Int) = (312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081 : Int) * 38106134860090994481475433518520814065977933738236254864275455474853515625 * 3365102521704561534765625 := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogP3 * (q11EdgeS000G034082P08LogY ^ 2)) = N3.frac (312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081) (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081 : Int) * 128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 = (312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081 : Int) * 128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 := rfl
  have hBridge19 : (q11EdgeS000G034082P08LogP3 * (q11EdgeS000G034082P08LogY ^ 2)) = q11EdgeS000G034082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 3 q11EdgeS000G034082P08LogP3 q11EdgeS000G034082P08LogP4 q11EdgeS000G034082P08LogP3_exact hBridge19
theorem q11EdgeS000G034082P08LogP5_exact : (q11EdgeS000G034082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P08LogP5 := by
  have hBridge1 : q11EdgeS000G034082P08LogP5 = N3.frac (41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649) (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625) := rfl
  have hBridge2 : q11EdgeS000G034082P08LogP4 = N3.frac (312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081) (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625) := rfl
  have hBridge3 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt4 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge8 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge10 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge9.trans hBridge8
  have hInt11 : (128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312283696171885070989986711426939891775897243040070252501529255711387581184058960913875434081 : Int) * (132934384094086356470329 : Int) * (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 : Int) = (41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649 : Int) * 128231050510106304680021665086453325277398276109781463811398293756778826873772777616977691650390625 * 3365102521704561534765625 := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogP4 * (q11EdgeS000G034082P08LogY ^ 2)) = N3.frac (41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649) (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649 : Int) * 431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 = (41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649 : Int) * 431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 := rfl
  have hBridge19 : (q11EdgeS000G034082P08LogP4 * (q11EdgeS000G034082P08LogY ^ 2)) = q11EdgeS000G034082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 4 q11EdgeS000G034082P08LogP4 q11EdgeS000G034082P08LogP5 q11EdgeS000G034082P08LogP4_exact hBridge19
theorem q11EdgeS000G034082P08LogP6_exact : (q11EdgeS000G034082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P08LogP6 := by
  have hBridge1 : q11EdgeS000G034082P08LogP6 = N3.frac (5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521) (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625) := rfl
  have hBridge2 : q11EdgeS000G034082P08LogP5 = N3.frac (41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649) (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625) := rfl
  have hBridge3 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hInt4 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge8 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge10 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge9.trans hBridge8
  have hInt11 : (431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41513240813234335188750048168801711238489360697779778920167797129633763776021267115509590474540577562261617871882649 : Int) * (132934384094086356470329 : Int) * (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 : Int) = (5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521 : Int) * 431510631432383727608743882092269350866993348066740208741177902550310692917215854558503564463981092558242380619049072265625 * 3365102521704561534765625 := rfl
  have hBridge15 : (q11EdgeS000G034082P08LogP5 * (q11EdgeS000G034082P08LogY ^ 2)) = N3.frac (5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521) (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521 : Int) * 1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 = (5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521 : Int) * 1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 := rfl
  have hBridge19 : (q11EdgeS000G034082P08LogP5 * (q11EdgeS000G034082P08LogY ^ 2)) = q11EdgeS000G034082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08LogY ^ 2) 5 q11EdgeS000G034082P08LogP5 q11EdgeS000G034082P08LogP6 q11EdgeS000G034082P08LogP5_exact hBridge19
def q11EdgeS000G034082P08LogPositive : QI := ⟨((159579691099 : Rat) / 549755813888), ((319159385659 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P08LogPositive_exact : logPos q11EdgeS000G034082P08LogArgument q11EdgeS000G034082P08LogK = q11EdgeS000G034082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P08LogArgument q11EdgeS000G034082P08LogK q11EdgeS000G034082P08LogDown q11EdgeS000G034082P08LogUp q11EdgeS000G034082P08LogY q11EdgeS000G034082P08LogH0 q11EdgeS000G034082P08LogP6 q11EdgeS000G034082P08LogPositive
    q11EdgeS000G034082P08LogDown_exact q11EdgeS000G034082P08LogUp_exact q11EdgeS000G034082P08LogY_exact q11EdgeS000G034082P08LogH0_exact q11EdgeS000G034082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P08LogDown = N3.frac (734909949099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P08LogUp = N3.frac (183727487275) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G034082P08LogY = N3.frac (-364601678677) (1834421576875) := rfl
  have hBridge7 : q11EdgeS000G034082P08LogH0 = N3.frac (303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012) (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125) := rfl
  have hBridge8 : q11EdgeS000G034082P08LogP6 = N3.frac (5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521) (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734909949099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734909949098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834421576875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834421576874 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364601678677 : Int) * 1 < (0 : Int) * 1834421576875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364601678676 rfl
  have hBridge16 : q11EdgeS000G034082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082P08LogY) = N3.frac (364601678677) (1834421576875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364601678677) (1834421576875))
  have hInt18 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364601678677 : Int) * (303070616085427876635442426571536024982287893431002175690389078112621889038834951183467418071780543215412696031325527636810012 : Int) * (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 : Int) = (-110500055382419602259093975482568344534921975137037474331155139295128419605334049245831568438506152538686412192359623153823687152520514124 : Int) * 1834421576875 * 299036867582641923232859510289942660150826390210250964657636286467365310191630587209042970173538897142861969769001007080078125 := rfl
  have hBridge22 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0) = N3.frac (-110500055382419602259093975482568344534921975137037474331155139295128419605334049245831568438506152538686412192359623153823687152520514124) (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110500055382419602259093975482568344534921975137037474331155139295128419605334049245831568438506152538686412192359623153823687152520514124 : Int) * (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 : Int) = (-221000110764839204518187950965136689069843950274074948662310278590256839210668098491663136877012305077372824384719246307647374305041028248 : Int) * 1 * 548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) = N3.frac (-221000110764839204518187950965136689069843950274074948662310278590256839210668098491663136877012305077372824384719246307647374305041028248) (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2663722322931560375660483747373917284014707020419624731033760177062228955060684863925891249045505428787678522458369776106674731153134416672401130199432373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364601678677 : Int) * (5518537099256794969358587593729739363651107557091216016319870504775101113385001419333883940238554353215813713910864913614073776101738421521 : Int) * (2663722322931560375660483747373917284014707020419624731033760177062228955060684863925891249045505428787678522458369776106674731153134416672401130199432373046875 : Int) = (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717 : Int) * 1834421576875 * 1452077513975442115565245562863095880044041809384544737726244194345305326374193662094427848526832341033640472212770333726439275778830051422119140625 := rfl
  have hBridge32 : ((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) = N3.frac (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717) (2663722322931560375660483747373917284014707020419624731033760177062228955060684863925891249045505428787678522458369776106674731153134416672401130199432373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834421576875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364601678677 : Int) * (-364601678677 : Int) * (3365102521704561534765625 : Int) = (132934384094086356470329 : Int) * 1834421576875 * 1834421576875 := rfl
  have hBridge37 : (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) = N3.frac (132934384094086356470329) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082P08LogY ^ 2) = (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogY) := pow_two q11EdgeS000G034082P08LogY
  have hBridge39 : (q11EdgeS000G034082P08LogY ^ 2) = N3.frac (132934384094086356470329) (3365102521704561534765625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365102521704561534765625 - (132934384094086356470329 : Int) * 1) * (3365102521704561534765625 : Int) = (3232168137610475178295296 : Int) * 1 * 3365102521704561534765625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2)) = N3.frac (3232168137610475178295296) (3365102521704561534765625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2663722322931560375660483747373917284014707020419624731033760177062228955060684863925891249045505428787678522458369776106674731153134416672401130199432373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365102521704561534765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2558495131750113173210549732981760344741932533872211687728513980495229675163695521272448252250091964024430493291156825000000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232168137610475178295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717 : Int) * 3365102521704561534765625 * (2558495131750113173210549732981760344741932533872211687728513980495229675163695521272448252250091964024430493291156825000000000000000000000000000000000000000000 : Int) = (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717 : Int) * 2663722322931560375660483747373917284014707020419624731033760177062228955060684863925891249045505428787678522458369776106674731153134416672401130199432373046875 * (3232168137610475178295296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))) = N3.frac (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717) (2558495131750113173210549732981760344741932533872211687728513980495229675163695521272448252250091964024430493291156825000000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2558495131750113173210549732981760344741932533872211687728513980495229675163695521272448252250091964024430493291156825000000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717 : Int) * (1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 : Int) = (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717 : Int) * 1 * 2558495131750113173210549732981760344741932533872211687728513980495229675163695521272448252250091964024430493291156825000000000000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2)))) = N3.frac (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717) (1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G034082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G034082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G034082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183727487275 : Int) * 1099511627776 - (734909949099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G034082P08LogUp - q11EdgeS000G034082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734909949099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734909949099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734909949099 : Int) = (1 : Int) * 1099511627776 * (734909949099 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082P08LogUp - q11EdgeS000G034082P08LogDown) / q11EdgeS000G034082P08LogDown) = N3.frac (1) (734909949099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-221000110764839204518187950965136689069843950274074948662310278590256839210668098491663136877012305077372824384719246307647374305041028248 : Int) * 1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 - (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717 : Int) * 548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375) * (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 : Int) = (-2645590811893426498717762061494884439600088333937500723795187335172199374697666314452185852692533301010399664736050152793369726273578878710312485479058922747471 : Int) * 548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 * 1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) = N3.frac (-2645590811893426498717762061494884439600088333937500723795187335172199374697666314452185852692533301010399664736050152793369726273578878710312485479058922747471) (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2645590811893426498717762061494884439600088333937500723795187335172199374697666314452185852692533301010399664736050152793369726273578878710312485479058922747471 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000) * (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 : Int) = (1906170984865511182411291386093252404186459683363775310612710491166016280403711417786132224060505672859501752833007222942347918073961678587187514520941077252529 : Int) * 6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) + ((q11EdgeS000G034082P08LogK : Rat) * L2.lo)) = N3.frac (1906170984865511182411291386093252404186459683363775310612710491166016280403711417786132224060505672859501752833007222942347918073961678587187514520941077252529) (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-221000110764839204518187950965136689069843950274074948662310278590256839210668098491663136877012305077372824384719246307647374305041028248 : Int) * 1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 + (2012067890230329614926949814639609051444879571065737974761453413832261210292583231283161687757268065018191673354419174252671889699218073624504823607717 : Int) * 548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375) * (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) = (-39683861868542942385295670223672995139501531086551056912804161914319164890296768331724970172781099600536712958239234595319993059192212166975103944012141005623647 : Int) * 548559682174710566195304840681416903087211172063852637376751051131683495548404490215494810605376816095957286734119406901299953460693359375 * 1279247565875056586605274866490880172370966266936105843864256990247614837581847760636224126125045982012215246645578412500000000000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) = N3.frac (-39683861868542942385295670223672995139501531086551056912804161914319164890296768331724970172781099600536712958239234595319993059192212166975103944012141005623647) (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734909949099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39683861868542942385295670223672995139501531086551056912804161914319164890296768331724970172781099600536712958239234595319993059192212166975103944012141005623647 : Int) * 734909949099 + (1 : Int) * 98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000) * (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) = (-39683861868408909552166736617837647089611273965629390158252122040823186622117186925698823534817431564042046582451786107819993059192212166975103944012141005623647 : Int) * 98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 * 734909949099 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) + ((q11EdgeS000G034082P08LogUp - q11EdgeS000G034082P08LogDown) / q11EdgeS000G034082P08LogDown)) = N3.frac (-39683861868408909552166736617837647089611273965629390158252122040823186622117186925698823534817431564042046582451786107819993059192212166975103944012141005623647) (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39683861868408909552166736617837647089611273965629390158252122040823186622117186925698823534817431564042046582451786107819993059192212166975103944012141005623647 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000) * (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Int) = (28592565082975155664867567158556784924355552458609548131138909756804128354381026846125013958971955321575463938795703068830712180012605730249896055987858994376353 : Int) * 98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) + ((q11EdgeS000G034082P08LogUp - q11EdgeS000G034082P08LogDown) / q11EdgeS000G034082P08LogDown)) + ((q11EdgeS000G034082P08LogK : Rat) * L2.hi)) = N3.frac (28592565082975155664867567158556784924355552458609548131138909756804128354381026846125013958971955321575463938795703068830712180012605730249896055987858994376353) (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319159382198 : Int) * 6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 ≤ (1906170984865511182411291386093252404186459683363775310612710491166016280403711417786132224060505672859501752833007222942347918073961678587187514520941077252529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236974427321049129313833779231004652089208857212275484489827344174287876192052279802260470847276560576801455596208139826295984443868028663560689311126602645504 rfl
  have hInt115 : (1906170984865511182411291386093252404186459683363775310612710491166016280403711417786132224060505672859501752833007222942347918073961678587187514520941077252529 : Int) * 1099511627776 < ((319159382198 : Int)+1) * 6566804171491957144573744314653184884837626836938676665169852549937756166253485171265950514108569374329371599447302517500000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6329829744170908015259910535422180232748417979726401180680025205763468290061432891463690043261292813752570143851094377673704015556131971336439310688873397354495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) + ((q11EdgeS000G034082P08LogK : Rat) * L2.lo))) = N3.frac (319159382198) 1099511627776 := root129_rdn_cert (319159382198 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319159385659 : Int)-1) * 98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 < (28592565082975155664867567158556784924355552458609548131138909756804128354381026846125013958971955321575463938795703068830712180012605730249896055987858994376353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26763116792224445851558651439283606149516343157706788564990096115364427073464372775172729795448756795743060865763007802009658666368375774013274599906316992380927 rfl
  have hInt119 : (28592565082975155664867567158556784924355552458609548131138909756804128354381026846125013958971955321575463938795703068830712180012605730249896055987858994376353 : Int) * 1099511627776 ≤ (319159385659 : Int) * 98502062572379357168606164719797773272564402554080149977547788249066342493802277568989257711628540614940573991709537762500000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71738945780154911317047513280514167123048059396373361412557692133701915420337904793816527916179783819197513125946529960490341333631624225986725400093683007619072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) + ((q11EdgeS000G034082P08LogUp - q11EdgeS000G034082P08LogDown) / q11EdgeS000G034082P08LogDown)) + ((q11EdgeS000G034082P08LogK : Rat) * L2.hi))) = N3.frac (319159385659) 1099511627776 := root129_rup_cert (319159385659 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082P08LogPositive.lo = N3.frac (159579691099) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G034082P08LogPositive.hi = N3.frac (319159385659) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319159382198 : Int) * 549755813888 = (159579691099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) + ((q11EdgeS000G034082P08LogK : Rat) * L2.lo))) = q11EdgeS000G034082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319159385659 : Int) * 1099511627776 = (319159385659 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082P08LogY * q11EdgeS000G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P08LogY) * q11EdgeS000G034082P08LogP6) / ((1 : Rat) - (q11EdgeS000G034082P08LogY ^ 2))))) + ((q11EdgeS000G034082P08LogUp - q11EdgeS000G034082P08LogDown) / q11EdgeS000G034082P08LogDown)) + ((q11EdgeS000G034082P08LogK : Rat) * L2.hi))) = q11EdgeS000G034082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082P08LogValue : QI := ⟨((159579691099 : Rat) / 549755813888), ((319159385659 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P08LogValue_exact : logI q11EdgeS000G034082P08LogArgument = q11EdgeS000G034082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P08LogArgument q11EdgeS000G034082P08LogK q11EdgeS000G034082P08LogPositive q11EdgeS000G034082P08LogValue q11EdgeS000G034082P08LogK_exact q11EdgeS000G034082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P08LogArgument = N3.frac (2091667137648899438421317171781746620497041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (2091667137648899438421317171781746620497041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091667137648899438421317171781746620497040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P08LogPositive.lo = N3.frac (159579691099) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G034082P08LogPositive.hi = N3.frac (319159385659) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G034082P08LogValue.lo = N3.frac (159579691099) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G034082P08LogValue.hi = N3.frac (319159385659) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159579691099 : Int) * 549755813888 = (159579691099 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G034082P08LogPositive.lo = q11EdgeS000G034082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319159385659 : Int) * 1099511627776 = (319159385659 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G034082P08LogPositive.hi = q11EdgeS000G034082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P08AtanMagnitude : Rat := ((1444273914162402426071 : Rat) / 75762777925000000000)
def q11EdgeS000G034082P08AtanReduced : Rat := ((75762777925000000000 : Rat) / 1444273914162402426071)
def q11EdgeS000G034082P08AtanRatio : Rat := ((75762777925000000000 : Rat) / 1444273914162402426071)
def q11EdgeS000G034082P08AtanDown : Rat := ((3604841439 : Rat) / 68719476736)
def q11EdgeS000G034082P08AtanUp : Rat := ((57677463025 : Rat) / 1099511627776)
def q11EdgeS000G034082P08AtanIndex : Nat := 0
theorem q11EdgeS000G034082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P08AtanArgument = q11EdgeS000G034082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P08AtanArgument = N3.frac (1444273914162402426071) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (1444273914162402426071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444273914162402426071 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P08AtanMagnitude = N3.frac (1444273914162402426071) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444273914162402426071 : Int) * 75762777925000000000 = (1444273914162402426071 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082P08AtanArgument = q11EdgeS000G034082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P08AtanMagnitude = q11EdgeS000G034082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P08AtanMagnitude = N3.frac (1444273914162402426071) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (1444273914162402426071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1368511136237402426070 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (1444273914162402426071 : Int) = (75762777925000000000 : Int) * 1 * (1444273914162402426071 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P08AtanMagnitude) = N3.frac (75762777925000000000) (1444273914162402426071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P08AtanReduced = N3.frac (75762777925000000000) (1444273914162402426071) := rfl
  have hInt14 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 1444273914162402426071 = (75762777925000000000 : Int) * 1444273914162402426071 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P08AtanMagnitude) = q11EdgeS000G034082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P08AtanIndex_exact : atIdx q11EdgeS000G034082P08AtanReduced = q11EdgeS000G034082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P08AtanReduced = N3.frac (75762777925000000000) (1444273914162402426071) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1444273914162402426071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1444273914162402426070 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 1444273914162402426071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838171690762402426070 rfl
  have hBridge13 : q11EdgeS000G034082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P08AtanIndex]
theorem q11EdgeS000G034082P08AtanRatio_exact : (q11EdgeS000G034082P08AtanReduced - (q11EdgeS000G034082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P08AtanReduced * ((q11EdgeS000G034082P08AtanIndex : Rat) / 4)) = q11EdgeS000G034082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P08AtanReduced = N3.frac (75762777925000000000) (1444273914162402426071) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 1444273914162402426071) * (1444273914162402426071 : Int) = (75762777925000000000 : Int) * 1444273914162402426071 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P08AtanReduced - ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (1444273914162402426071) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1444273914162402426071 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P08AtanReduced * ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P08AtanReduced * ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (1444273914162402426071 : Int) = (75762777925000000000 : Int) * 1444273914162402426071 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P08AtanReduced - ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P08AtanReduced * ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (1444273914162402426071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P08AtanRatio = N3.frac (75762777925000000000) (1444273914162402426071) := rfl
  have hInt35 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1444273914162402426071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 1444273914162402426071 = (75762777925000000000 : Int) * 1444273914162402426071 := rfl
  have hBridge38 : ((q11EdgeS000G034082P08AtanReduced - ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P08AtanReduced * ((q11EdgeS000G034082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P08AtanDown_exact : rdn q11EdgeS000G034082P08AtanRatio = q11EdgeS000G034082P08AtanDown := by
  have hBridge1 : q11EdgeS000G034082P08AtanRatio = N3.frac (75762777925000000000) (1444273914162402426071) := rfl
  have hInt2 : 0 < (1444273914162402426071 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57677463024 : Int) * 1444273914162402426071 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518633784082003901296 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((57677463024 : Int)+1) * 1444273914162402426071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925640130080398524774 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P08AtanRatio) = N3.frac (57677463024) 1099511627776 := root129_rdn_cert (57677463024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57677463024 : Int) * 68719476736 = (3604841439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P08AtanRatio) = q11EdgeS000G034082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P08AtanUp_exact : rup q11EdgeS000G034082P08AtanRatio = q11EdgeS000G034082P08AtanUp := by
  have hBridge1 : q11EdgeS000G034082P08AtanRatio = N3.frac (75762777925000000000) (1444273914162402426071) := rfl
  have hInt2 : 0 < (1444273914162402426071 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57677463025 : Int)-1) * 1444273914162402426071 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518633784082003901295 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (57677463025 : Int) * 1444273914162402426071 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 925640130080398524775 rfl
  have hBridge5 : (rup q11EdgeS000G034082P08AtanRatio) = N3.frac (57677463025) 1099511627776 := root129_rup_cert (57677463025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P08AtanUp = N3.frac (57677463025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57677463025 : Int) * 1099511627776 = (57677463025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P08AtanRatio) = q11EdgeS000G034082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P08AtanH0 : Rat := ((903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G034082P08AtanH1 : Rat := ((191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G034082P08AtanH2 : Rat := ((8093141739748406911387464033748742744782113464852180869386013047197 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G034082P08AtanH3 : Rat := ((244784353946037789280263689134549884617767815 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G034082P08AtanH4 : Rat := ((51829077375363113034167 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G034082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P08AtanP1 : Rat := ((12994881800331590721 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G034082P08AtanP2 : Rat := ((168866953004589204450853508006253299841 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G034082P08AtanP3 : Rat := ((2194406094276786284094740096269290216078926598002906375361 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G034082P08AtanP4 : Rat := ((28516047817054138944640401090245933028671653964831741467820488214901450625281 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G034082P08AtanP5 : Rat := ((370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G034082P08AtanP6 : Rat := ((4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G034082P08AtanH6_exact : hsum (-q11EdgeS000G034082P08AtanDown ^ 2) 6 0 = q11EdgeS000G034082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge8 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (-12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P08AtanH5_exact : hsum (-q11EdgeS000G034082P08AtanDown ^ 2) 5 1 = q11EdgeS000G034082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge8 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (-12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12994881800331590721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH6)) = q11EdgeS000G034082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P08AtanDown ^ 2) 5 0 q11EdgeS000G034082P08AtanH6 q11EdgeS000G034082P08AtanH5 q11EdgeS000G034082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64dec6e7383d4b34 : q11EdgeS000G034082P08AtanH4 = N3.frac (51829077375363113034167) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanH4_exact : hsum (-q11EdgeS000G034082P08AtanDown ^ 2) 4 2 = q11EdgeS000G034082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge8 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (-12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P08AtanH4 = N3.frac (51829077375363113034167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_64dec6e7383d4b34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12994881800331590721 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-12994881800331590721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH5) = N3.frac (-12994881800331590721) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-12994881800331590721 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51829077375363113034167 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH5)) = N3.frac (51829077375363113034167) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51829077375363113034167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51829077375363113034167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH5)) = q11EdgeS000G034082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P08AtanDown ^ 2) 4 1 q11EdgeS000G034082P08AtanH5 q11EdgeS000G034082P08AtanH4 q11EdgeS000G034082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_292caf117f1d1b2f : q11EdgeS000G034082P08AtanH3 = N3.frac (244784353946037789280263689134549884617767815) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanH3_exact : hsum (-q11EdgeS000G034082P08AtanDown ^ 2) 3 3 = q11EdgeS000G034082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge8 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (-12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P08AtanH3 = N3.frac (244784353946037789280263689134549884617767815) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_292caf117f1d1b2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P08AtanH4 = N3.frac (51829077375363113034167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_64dec6e7383d4b34
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12994881800331590721 : Int) * (51829077375363113034167 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-74834748257009325232744552083155992573823 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH4) = N3.frac (-74834748257009325232744552083155992573823) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-74834748257009325232744552083155992573823 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244784353946037789280263689134549884617767815 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH4)) = N3.frac (244784353946037789280263689134549884617767815) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244784353946037789280263689134549884617767815 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244784353946037789280263689134549884617767815 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH4)) = q11EdgeS000G034082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P08AtanDown ^ 2) 3 2 q11EdgeS000G034082P08AtanH4 q11EdgeS000G034082P08AtanH3 q11EdgeS000G034082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c73c699ae629b391 : q11EdgeS000G034082P08AtanH2 = N3.frac (8093141739748406911387464033748742744782113464852180869386013047197) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanH2_exact : hsum (-q11EdgeS000G034082P08AtanDown ^ 2) 2 4 = q11EdgeS000G034082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge8 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (-12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P08AtanH2 = N3.frac (8093141739748406911387464033748742744782113464852180869386013047197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c73c699ae629b391
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P08AtanH3 = N3.frac (244784353946037789280263689134549884617767815) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_292caf117f1d1b2f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12994881800331590721 : Int) * (244784353946037789280263689134549884617767815 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-3180943746099292870444819578776108754561776198020139439186444615 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH3) = N3.frac (-3180943746099292870444819578776108754561776198020139439186444615) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-3180943746099292870444819578776108754561776198020139439186444615 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8093141739748406911387464033748742744782113464852180869386013047197 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH3)) = N3.frac (8093141739748406911387464033748742744782113464852180869386013047197) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8093141739748406911387464033748742744782113464852180869386013047197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8093141739748406911387464033748742744782113464852180869386013047197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH3)) = q11EdgeS000G034082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P08AtanDown ^ 2) 2 3 q11EdgeS000G034082P08AtanH3 q11EdgeS000G034082P08AtanH2 q11EdgeS000G034082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_242b168a07b94dd8 : q11EdgeS000G034082P08AtanH1 = N3.frac (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanH1_exact : hsum (-q11EdgeS000G034082P08AtanDown ^ 2) 1 5 = q11EdgeS000G034082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge8 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (-12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P08AtanH1 = N3.frac (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_242b168a07b94dd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P08AtanH2 = N3.frac (8093141739748406911387464033748742744782113464852180869386013047197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c73c699ae629b391
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12994881800331590721 : Int) * (8093141739748406911387464033748742744782113464852180869386013047197 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-105169420301360520256421537726664475176363445169528364861606620934484951208235460259037 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH2) = N3.frac (-105169420301360520256421537726664475176363445169528364861606620934484951208235460259037) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-105169420301360520256421537726664475176363445169528364861606620934484951208235460259037 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH2)) = N3.frac (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH2)) = q11EdgeS000G034082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P08AtanDown ^ 2) 1 4 q11EdgeS000G034082P08AtanH2 q11EdgeS000G034082P08AtanH1 q11EdgeS000G034082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80271f211efa21fa : q11EdgeS000G034082P08AtanH0 = N3.frac (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanH0_exact : hsum (-q11EdgeS000G034082P08AtanDown ^ 2) 0 6 = q11EdgeS000G034082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge8 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (-12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P08AtanH0 = N3.frac (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_80271f211efa21fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P08AtanH1 = N3.frac (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_242b168a07b94dd8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12994881800331590721 : Int) * (191153937756863775669052900923346030013146527721470286119993811241062951496200643199449449 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-828007608939462258521281982506292009774801816548492195649103004387909800479074158784610871623099129865654243 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH1) = N3.frac (-828007608939462258521281982506292009774801816548492195649103004387909800479074158784610871623099129865654243) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-828007608939462258521281982506292009774801816548492195649103004387909800479074158784610871623099129865654243 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH1)) = N3.frac (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P08AtanDown ^ 2)) * q11EdgeS000G034082P08AtanH1)) = q11EdgeS000G034082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P08AtanDown ^ 2) 0 5 q11EdgeS000G034082P08AtanH1 q11EdgeS000G034082P08AtanH0 q11EdgeS000G034082P08AtanH1_exact hBridge33
theorem q11EdgeS000G034082P08AtanP0_exact : (q11EdgeS000G034082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1efbd82e67ac79d0 : q11EdgeS000G034082P08AtanP1 = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanP1_exact : (q11EdgeS000G034082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P08AtanP1 = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1efbd82e67ac79d0
  have hBridge2 : q11EdgeS000G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge10 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12994881800331590721 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08AtanP0 * (q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12994881800331590721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (12994881800331590721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P08AtanP0 * (q11EdgeS000G034082P08AtanDown ^ 2)) = q11EdgeS000G034082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08AtanDown ^ 2) 0 q11EdgeS000G034082P08AtanP0 q11EdgeS000G034082P08AtanP1 q11EdgeS000G034082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_81514c3a03a1b3a5 : q11EdgeS000G034082P08AtanP2 = N3.frac (168866953004589204450853508006253299841) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanP2_exact : (q11EdgeS000G034082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P08AtanP2 = N3.frac (168866953004589204450853508006253299841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_81514c3a03a1b3a5
  have hBridge2 : q11EdgeS000G034082P08AtanP1 = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1efbd82e67ac79d0
  have hBridge3 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge10 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12994881800331590721 : Int) * (12994881800331590721 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (168866953004589204450853508006253299841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08AtanP1 * (q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (168866953004589204450853508006253299841) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168866953004589204450853508006253299841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (168866953004589204450853508006253299841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P08AtanP1 * (q11EdgeS000G034082P08AtanDown ^ 2)) = q11EdgeS000G034082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08AtanDown ^ 2) 1 q11EdgeS000G034082P08AtanP1 q11EdgeS000G034082P08AtanP2 q11EdgeS000G034082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_065dc54301e69a1c : q11EdgeS000G034082P08AtanP3 = N3.frac (2194406094276786284094740096269290216078926598002906375361) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanP3_exact : (q11EdgeS000G034082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P08AtanP3 = N3.frac (2194406094276786284094740096269290216078926598002906375361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_065dc54301e69a1c
  have hBridge2 : q11EdgeS000G034082P08AtanP2 = N3.frac (168866953004589204450853508006253299841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_81514c3a03a1b3a5
  have hBridge3 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge10 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168866953004589204450853508006253299841 : Int) * (12994881800331590721 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (2194406094276786284094740096269290216078926598002906375361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08AtanP2 * (q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (2194406094276786284094740096269290216078926598002906375361) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2194406094276786284094740096269290216078926598002906375361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (2194406094276786284094740096269290216078926598002906375361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P08AtanP2 * (q11EdgeS000G034082P08AtanDown ^ 2)) = q11EdgeS000G034082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08AtanDown ^ 2) 2 q11EdgeS000G034082P08AtanP2 q11EdgeS000G034082P08AtanP3 q11EdgeS000G034082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff358fa74bb2cb9d : q11EdgeS000G034082P08AtanP4 = N3.frac (28516047817054138944640401090245933028671653964831741467820488214901450625281) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanP4_exact : (q11EdgeS000G034082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P08AtanP4 = N3.frac (28516047817054138944640401090245933028671653964831741467820488214901450625281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ff358fa74bb2cb9d
  have hBridge2 : q11EdgeS000G034082P08AtanP3 = N3.frac (2194406094276786284094740096269290216078926598002906375361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_065dc54301e69a1c
  have hBridge3 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge10 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2194406094276786284094740096269290216078926598002906375361 : Int) * (12994881800331590721 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (28516047817054138944640401090245933028671653964831741467820488214901450625281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08AtanP3 * (q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (28516047817054138944640401090245933028671653964831741467820488214901450625281) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28516047817054138944640401090245933028671653964831741467820488214901450625281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (28516047817054138944640401090245933028671653964831741467820488214901450625281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P08AtanP3 * (q11EdgeS000G034082P08AtanDown ^ 2)) = q11EdgeS000G034082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08AtanDown ^ 2) 3 q11EdgeS000G034082P08AtanP3 q11EdgeS000G034082P08AtanP4 q11EdgeS000G034082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_55d22f79dbde80c3 : q11EdgeS000G034082P08AtanP5 = N3.frac (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanP5_exact : (q11EdgeS000G034082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P08AtanP5 = N3.frac (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_55d22f79dbde80c3
  have hBridge2 : q11EdgeS000G034082P08AtanP4 = N3.frac (28516047817054138944640401090245933028671653964831741467820488214901450625281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ff358fa74bb2cb9d
  have hBridge3 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge10 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28516047817054138944640401090245933028671653964831741467820488214901450625281 : Int) * (12994881800331590721 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08AtanP4 * (q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P08AtanP4 * (q11EdgeS000G034082P08AtanDown ^ 2)) = q11EdgeS000G034082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08AtanDown ^ 2) 4 q11EdgeS000G034082P08AtanP4 q11EdgeS000G034082P08AtanP5 q11EdgeS000G034082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aca1b0f1ee6ec9b8 : q11EdgeS000G034082P08AtanP6 = N3.frac (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanP6_exact : (q11EdgeS000G034082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P08AtanP6 = N3.frac (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_aca1b0f1ee6ec9b8
  have hBridge2 : q11EdgeS000G034082P08AtanP5 = N3.frac (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_55d22f79dbde80c3
  have hBridge3 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3604841439 : Int) * (3604841439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12994881800331590721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P08AtanDown ^ 2) = (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanDown) := pow_two q11EdgeS000G034082P08AtanDown
  have hBridge10 : (q11EdgeS000G034082P08AtanDown ^ 2) = N3.frac (12994881800331590721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (370562670795222216642106213701024522321547989283784784672946813767937543509813861742582827617601 : Int) * (12994881800331590721 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P08AtanP5 * (q11EdgeS000G034082P08AtanDown ^ 2)) = N3.frac (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P08AtanP5 * (q11EdgeS000G034082P08AtanDown ^ 2)) = q11EdgeS000G034082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P08AtanDown ^ 2) 5 q11EdgeS000G034082P08AtanP5 q11EdgeS000G034082P08AtanP6 q11EdgeS000G034082P08AtanP5_exact hBridge19
def q11EdgeS000G034082P08AtanSeries : QI := ⟨((199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Rat) / (5005 * 2 ^ 468)), ((199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G034082P08AtanShifted : QI := ⟨((199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Rat) / (5005 * 2 ^ 468)), ((199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G034082P08AtanPositive : QI := ⟨((110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613 : Rat) / (95462799072265625 * 2 ^ 468)), ((110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G034082P08AtanValue : QI := ⟨((1669484181075 : Rat) / 1099511627776), ((1669484181077 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_76dea5781094bac4 : q11EdgeS000G034082P08AtanSeries.lo = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a03869a060f83a00 : q11EdgeS000G034082P08AtanSeries.hi = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanSeries_exact : atser q11EdgeS000G034082P08AtanRatio = q11EdgeS000G034082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P08AtanRatio q11EdgeS000G034082P08AtanDown q11EdgeS000G034082P08AtanUp q11EdgeS000G034082P08AtanH0 q11EdgeS000G034082P08AtanP6 q11EdgeS000G034082P08AtanSeries
    q11EdgeS000G034082P08AtanDown_exact q11EdgeS000G034082P08AtanUp_exact q11EdgeS000G034082P08AtanH0_exact q11EdgeS000G034082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P08AtanDown = N3.frac (3604841439) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G034082P08AtanUp = N3.frac (57677463025) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P08AtanH0 = N3.frac (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_80271f211efa21fa
  have hBridge7 : q11EdgeS000G034082P08AtanP6 = N3.frac (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_aca1b0f1ee6ec9b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3604841439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3604841439 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3604841439 : Int) * (903360886758986330478928747781388463529862979513154658026657921035512564868645176574739503506512851537429311517 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (3256472758960580329744991066330728446288990282541027956870370440426405484443667724304093042870563333608180041689721552963 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanH0) = N3.frac (3256472758960580329744991066330728446288990282541027956870370440426405484443667724304093042870563333608180041689721552963) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3604841439 : Int) * (4815418106599099853182836528261928404829680513565732625066105972959493190864351410081793920591517950773739027880321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17358818736779354510852305160641494159781200052432554617232548925689794522866150190920933104406579300861536560674557473421919 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanP6) = N3.frac (17358818736779354510852305160641494159781200052432554617232548925689794522866150190920933104406579300861536560674557473421919) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17358818736779354510852305160641494159781200052432554617232548925689794522866150190920933104406579300861536560674557473421919 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (17358818736779354510852305160641494159781200052432554617232548925689794522866150190920933104406579300861536560674557473421919 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanP6) / (13 : Rat)) = N3.frac (17358818736779354510852305160641494159781200052432554617232548925689794522866150190920933104406579300861536560674557473421919) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3256472758960580329744991066330728446288990282541027956870370440426405484443667724304093042870563333608180041689721552963 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (17358818736779354510852305160641494159781200052432554617232548925689794522866150190920933104406579300861536560674557473421919 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanH0) - ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanP6) / (13 : Rat))) = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3256472758960580329744991066330728446288990282541027956870370440426405484443667724304093042870563333608180041689721552963 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (17358818736779354510852305160641494159781200052432554617232548925689794522866150190920933104406579300861536560674557473421919 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (199917351520815320221775703643553546030167696047312589450928522795566149701201011263198223880359072161732434558999421328978243834954813788195039 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanH0) + ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanP6) / (13 : Rat))) = N3.frac (199917351520815320221775703643553546030167696047312589450928522795566149701201011263198223880359072161732434558999421328978243834954813788195039) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57677463025 : Int) * 68719476736 - (3604841439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G034082P08AtanUp - q11EdgeS000G034082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((199917351520815320221775703643553546030167696047312589450928522795566149701201011263198223880359072161732434558999421328978243834954813788195039 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanH0) + ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P08AtanUp - q11EdgeS000G034082P08AtanDown)) = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P08AtanSeries.lo = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_76dea5781094bac4
  have hBridge52 : q11EdgeS000G034082P08AtanSeries.hi = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a03869a060f83a00
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanH0) - ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanP6) / (13 : Rat))) = q11EdgeS000G034082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanH0) + ((q11EdgeS000G034082P08AtanDown * q11EdgeS000G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P08AtanUp - q11EdgeS000G034082P08AtanDown)) = q11EdgeS000G034082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c4e26ed66b99720 : q11EdgeS000G034082P08AtanShifted.lo = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_063bd99f75b31044 : q11EdgeS000G034082P08AtanShifted.hi = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanShifted_exact : atanS q11EdgeS000G034082P08AtanReduced = q11EdgeS000G034082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P08AtanReduced q11EdgeS000G034082P08AtanRatio q11EdgeS000G034082P08AtanIndex q11EdgeS000G034082P08AtanSeries q11EdgeS000G034082P08AtanShifted
    q11EdgeS000G034082P08AtanIndex_exact q11EdgeS000G034082P08AtanRatio_exact q11EdgeS000G034082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P08AtanSeries.lo = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_76dea5781094bac4
  have hBridge5 : q11EdgeS000G034082P08AtanSeries.hi = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a03869a060f83a00
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P08AtanSeries.lo) = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P08AtanSeries.hi) = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P08AtanShifted.lo = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c4e26ed66b99720
  have hBridge17 : q11EdgeS000G034082P08AtanShifted.hi = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_063bd99f75b31044
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P08AtanSeries.lo) = q11EdgeS000G034082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P08AtanSeries.hi) = q11EdgeS000G034082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ab368a47cb41284c : q11EdgeS000G034082P08AtanPositive.lo = N3.frac (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1def2e5e8ec58553 : q11EdgeS000G034082P08AtanPositive.hi = N3.frac (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P08AtanPositive_exact : atanP q11EdgeS000G034082P08AtanMagnitude = q11EdgeS000G034082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P08AtanMagnitude q11EdgeS000G034082P08AtanReduced q11EdgeS000G034082P08AtanShifted q11EdgeS000G034082P08AtanPositive
    q11EdgeS000G034082P08AtanReduced_exact q11EdgeS000G034082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P08AtanMagnitude = N3.frac (1444273914162402426071) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (1444273914162402426071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1368511136237402426070 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P08AtanShifted.lo = N3.frac (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c4e26ed66b99720
  have hBridge24 : q11EdgeS000G034082P08AtanShifted.hi = N3.frac (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_063bd99f75b31044
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (199917351524284623176544373236601036778076729531237431341492513285248212276445056174590012941187840137370239206093782081693700054205817703172319 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P08AtanShifted.hi) = N3.frac (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (199917351520815306855485276323450572673892722353362086419404482422499094432138338482056441273423425152613944165933359665595092115545559253317409 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P08AtanShifted.lo) = N3.frac (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P08AtanPositive.lo = N3.frac (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab368a47cb41284c
  have hBridge46 : q11EdgeS000G034082P08AtanPositive.hi = N3.frac (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1def2e5e8ec58553
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P08AtanShifted.hi) = q11EdgeS000G034082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P08AtanShifted.lo) = q11EdgeS000G034082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P08AtanValue_exact : atanI q11EdgeS000G034082P08AtanArgument = q11EdgeS000G034082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P08AtanArgument q11EdgeS000G034082P08AtanMagnitude q11EdgeS000G034082P08AtanPositive q11EdgeS000G034082P08AtanValue
    q11EdgeS000G034082P08AtanMagnitude_exact q11EdgeS000G034082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P08AtanArgument = N3.frac (1444273914162402426071) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (1444273914162402426071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444273914162402426071 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P08AtanPositive.lo = N3.frac (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab368a47cb41284c
  have hBridge10 : q11EdgeS000G034082P08AtanPositive.hi = N3.frac (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1def2e5e8ec58553
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1669484181075 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39606681644843633936562839164853548350326389547368054628399518578577263872040162292338434206073502117210680526529460310991531899837052474376424389566621810688 rfl
  have hInt13 : (110472610518358969027867925948210396165293374235835514882053933511558347282940654032455489844249732976452269963292363149299342879513837004029492942203775259613 : Int) * 1099511627776 < ((1669484181075 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33149874657146615807424474004735705538473110657432483205777650359404728868110969832613289970374230795421647886257784100155281723187274591223575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P08AtanPositive.lo) = N3.frac (1669484181075) 1099511627776 := root129_rdn_cert (1669484181075 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1669484181077 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39606962356254054543536199587902574531422055305991480616360153112112550278090309220840423545516686138522553302168799288340689341461925799812273809290969481215 rfl
  have hInt17 : (110472610518425140985649370337713482181625463038199943407854895712570698319666828529423032934548168061072166657908130378622686099997654254257813642093799238691 : Int) * 1099511627776 ≤ (1669484181077 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33149593945736195200451113581686679357377444898809057217817015825869442462060822904111300630931046774109775110618445122806124281562401265787726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G034082P08AtanPositive.hi) = N3.frac (1669484181077) 1099511627776 := root129_rup_cert (1669484181077 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P08AtanValue.lo = N3.frac (1669484181075) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G034082P08AtanValue.hi = N3.frac (1669484181077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669484181075 : Int) * 1099511627776 = (1669484181075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P08AtanPositive.lo) = q11EdgeS000G034082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669484181077 : Int) * 1099511627776 = (1669484181077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P08AtanPositive.hi) = q11EdgeS000G034082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P08 : EV := ⟨⟨((-984138125539 : Rat) / 1099511627776), ((-246034530885 : Rat) / 274877906944)⟩, ⟨((159579691099 : Rat) / 1099511627776), ((319159385659 : Rat) / 2199023255552)⟩, ⟨((1669484181075 : Rat) / 1099511627776), ((1669484181077 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G034082P08AtU_exact : edge q11EdgeS000G034082P08U q11EdgeS000G034082Y = q11EdgeS000G034082P08 := by
  refine q11Edge082_exact q11EdgeS000G034082P08U q11EdgeS000G034082Y q11EdgeS000G034082P08LogArgument q11EdgeS000G034082P08AtanArgument q11EdgeS000G034082P08LogValue q11EdgeS000G034082P08AtanValue q11EdgeS000G034082P08
    q11EdgeS000G034082P08LogArgument_exact q11EdgeS000G034082P08AtanArgument_exact q11EdgeS000G034082P08LogValue_exact q11EdgeS000G034082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P08U = N3.frac (1444273914162402426071) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (1444273914162402426071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444273914162402426071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P08LogValue.lo = N3.frac (159579691099) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G034082P08LogValue.hi = N3.frac (319159385659) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159579691099 : Int) * (1099511627776 : Int) = (159579691099 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.lo) = N3.frac (159579691099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319159385659 : Int) * (2199023255552 : Int) = (319159385659 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.hi) = N3.frac (319159385659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P08AtanValue.lo = N3.frac (1669484181075) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G034082P08AtanValue.hi = N3.frac (1669484181077) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159579691099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939931936677 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939931936677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1444273914162402426071 : Int) * (-939931936677 : Int) * (1375352322632505362728112619520000 : Int) = (-1357519177230738170635958345906067 : Int) * 1250875650505354645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1357519177230738170635958345906067) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (1669484181075 : Int) * (4297976008226579258525351936 : Int) = (395264872687767852404296875 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.lo) = N3.frac (395264872687767852404296875) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1357519177230738170635958345906067 : Int) * 4297976008226579258525351936 + (395264872687767852404296875 : Int) * 1375352322632505362728112619520000) * (1375352322632505362728112619520000 : Int) = (-1231034417970652457866583345906067 : Int) * 1375352322632505362728112619520000 * 4297976008226579258525351936 := rfl
  have hBridge57 : ((q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.lo)) = N3.frac (-1231034417970652457866583345906067) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319159385659 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879863869893 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879863869893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1444273914162402426071 : Int) * (-1879863869893 : Int) * (2750704645265010725456225239040000 : Int) = (-2715038349462844324355841895180403 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2715038349462844324355841895180403) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (1669484181077 : Int) * (4297976008226579258525351936 : Int) = (395264872688241369766328125 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.hi) = N3.frac (395264872688241369766328125) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2715038349462844324355841895180403 : Int) * 4297976008226579258525351936 + (395264872688241369766328125 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (-2462068830942369847705391895180403 : Int) * 2750704645265010725456225239040000 * 4297976008226579258525351936 := rfl
  have hBridge77 : ((q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.hi)) = N3.frac (-2462068830942369847705391895180403) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375352322632505362728112619520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-984138125539 : Int) * 1375352322632505362728112619520000 ≤ (-1231034417970652457866583345906067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70963080947717780951709157163008 rfl
  have hInt80 : (-1231034417970652457866583345906067 : Int) * 1099511627776 < ((-984138125539 : Int)+1) * 1375352322632505362728112619520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304389241684787581776403462356991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.lo))) = N3.frac (-984138125539) 1099511627776 := root129_rdn_cert (-984138125539 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-984138123540 : Int)-1) * 2750704645265010725456225239040000 < (-2462068830942369847705391895180403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621278716151966724067304534966271 rfl
  have hInt84 : (-2462068830942369847705391895180403 : Int) * 1099511627776 ≤ (-984138123540 : Int) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129425929113044001388920704073728 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.hi))) = N3.frac (-984138123540) 1099511627776 := root129_rup_cert (-984138123540 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P08.g.lo = N3.frac (-984138125539) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-984138125539 : Int) * 1099511627776 = (-984138125539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.lo))) = q11EdgeS000G034082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P08.g.hi = N3.frac (-246034530885) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-984138123540 : Int) * 274877906944 = (-246034530885 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P08AtanValue.hi))) = q11EdgeS000G034082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P08.l.lo = N3.frac (159579691099) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159579691099 : Int) * 1099511627776 = (159579691099 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.lo) = q11EdgeS000G034082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P08.l.hi = N3.frac (319159385659) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319159385659 : Int) * 2199023255552 = (319159385659 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P08LogValue.hi) = q11EdgeS000G034082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P08.a.lo = N3.frac (1669484181075) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669484181075 : Int) * 1099511627776 = (1669484181075 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G034082P08AtanValue.lo = q11EdgeS000G034082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P08.a.hi = N3.frac (1669484181077) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669484181077 : Int) * 1099511627776 = (1669484181077 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G034082P08AtanValue.hi = q11EdgeS000G034082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P08_exact : edge (q11EdgeS000G034082X - pinnedEdge 8) q11EdgeS000G034082Y = q11EdgeS000G034082P08 := by
  rw [q11EdgeS000G034082P08U_exact]
  exact q11EdgeS000G034082P08AtU_exact

end Li2Lean.P0.Q11Data
end
