/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G026.Coordinates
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
def q11EdgeS004G026082F00U : Rat := ((14887166748253103666781 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082F00LogArgument : Rat := ((248250517445440128896184512262513987482901961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082F00AtanArgument : Rat := ((14887166748253103666781 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082F00U_exact : q11EdgeS004G026082X + frequencyEdge 0 = q11EdgeS004G026082F00U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 2 + (1 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (14887166748253103666781 : Int) * 6015342333485144845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G026082X + frequencyEdge 0) = N3.frac (14887166748253103666781) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082F00U = N3.frac (14887166748253103666781) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14887166748253103666781 : Int) * 6015342333485144845000 = (14887166748253103666781 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X + frequencyEdge 0) = q11EdgeS004G026082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082F00LogArgument_exact : q11EdgeS004G026082F00U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082F00LogArgument := by
  have hBridge1 : q11EdgeS004G026082F00U = N3.frac (14887166748253103666781) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14887166748253103666781 : Int) * (14887166748253103666781 : Int) * (36184343389018507536765812290630074025000000 : Int) = (221627733790292888487862012262513987482901961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082F00U * q11EdgeS004G026082F00U) = N3.frac (221627733790292888487862012262513987482901961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00U ^ 2) = (q11EdgeS004G026082F00U * q11EdgeS004G026082F00U) := pow_two q11EdgeS004G026082F00U
  have hBridge8 : (q11EdgeS004G026082F00U ^ 2) = N3.frac (221627733790292888487862012262513987482901961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((221627733790292888487862012262513987482901961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (248250517445440128896184512262513987482901961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082F00U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (248250517445440128896184512262513987482901961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082F00LogArgument = N3.frac (248250517445440128896184512262513987482901961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (248250517445440128896184512262513987482901961 : Int) * 36184343389018507536765812290630074025000000 = (248250517445440128896184512262513987482901961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082F00U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082F00AtanArgument_exact : q11EdgeS004G026082F00U / q11EdgeS004G026082Y = q11EdgeS004G026082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G026082F00U = N3.frac (14887166748253103666781) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14887166748253103666781 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (14887166748253103666781 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082F00U / q11EdgeS004G026082Y) = N3.frac (14887166748253103666781) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082F00AtanArgument = N3.frac (14887166748253103666781) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14887166748253103666781 : Int) * 5159727091150000000000 = (14887166748253103666781 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082F00U / q11EdgeS004G026082Y) = q11EdgeS004G026082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082F00LogK : Int := 3
def q11EdgeS004G026082F00LogDown : Rat := ((942929679551 : Rat) / 1099511627776)
def q11EdgeS004G026082F00LogUp : Rat := ((14733276243 : Rat) / 17179869184)
def q11EdgeS004G026082F00LogY : Rat := ((-156581948225 : Rat) / 2042441307327)
theorem q11EdgeS004G026082F00LogK_exact : logRed q11EdgeS004G026082F00LogArgument = q11EdgeS004G026082F00LogK := by
  have hBridge1 : q11EdgeS004G026082F00LogArgument = N3.frac (248250517445440128896184512262513987482901961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8052112243145410053215545422781362118363641 : Int) * 248250517445440128896184512262513987482901961 + (-55243258372798470976991083636846408111945094 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082F00LogArgument.num = (248250517445440128896184512262513987482901961 : Int) ∧ q11EdgeS004G026082F00LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (8052112243145410053215545422781362118363641) (-55243258372798470976991083636846408111945094) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 248250517445440128896184512262513987482901961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (248250517445440128896184512262513987482901961 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 248250517445440128896184512262513987482901961 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (289474747112148060294126498325040592200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (248250517445440128896184512262513987482901961 : Int) * 1 * (289474747112148060294126498325040592200000000 : Int) = (248250517445440128896184512262513987482901961 : Int) * 36184343389018507536765812290630074025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082F00LogArgument / pow2z (3 : Int)) = N3.frac (248250517445440128896184512262513987482901961) (289474747112148060294126498325040592200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (289474747112148060294126498325040592200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289474747112148060294126498325040592199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (248250517445440128896184512262513987482901961 : Int) * 3 ≤ (4 : Int) * 289474747112148060294126498325040592200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413147436112271854487952456512620406351294117 rfl
  have hBridge42 : (q11EdgeS004G026082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (289474747112148060294126498325040592200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289474747112148060294126498325040592199999999 rfl
  have hInt45 : (2 : Int) * 289474747112148060294126498325040592200000000 ≤ (248250517445440128896184512262513987482901961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165802058112024266100300540137460778048705883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G026082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 248250517445440128896184512262513987482901961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G026082F00LogDown_exact : rdn (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK) = q11EdgeS004G026082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogArgument = N3.frac (248250517445440128896184512262513987482901961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289474747112148060294126498325040592200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (248250517445440128896184512262513987482901961 : Int) * 1 * (289474747112148060294126498325040592200000000 : Int) = (248250517445440128896184512262513987482901961 : Int) * 36184343389018507536765812290630074025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK) = N3.frac (248250517445440128896184512262513987482901961) (289474747112148060294126498325040592200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (289474747112148060294126498325040592200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (942929679551 : Int) * 289474747112148060294126498325040592200000000 ≤ (248250517445440128896184512262513987482901961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105628238988161320309123161080754005132468736 rfl
  have hInt18 : (248250517445440128896184512262513987482901961 : Int) * 1099511627776 < ((942929679551 : Int)+1) * 289474747112148060294126498325040592200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183846508123986739985003337244286587067531263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK)) = N3.frac (942929679551) 1099511627776 := root129_rdn_cert (942929679551 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F00LogDown = N3.frac (942929679551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (942929679551 : Int) * 1099511627776 = (942929679551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK)) = q11EdgeS004G026082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F00LogUp_exact : rup (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK) = q11EdgeS004G026082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogArgument = N3.frac (248250517445440128896184512262513987482901961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289474747112148060294126498325040592200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (248250517445440128896184512262513987482901961 : Int) * 1 * (289474747112148060294126498325040592200000000 : Int) = (248250517445440128896184512262513987482901961 : Int) * 36184343389018507536765812290630074025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK) = N3.frac (248250517445440128896184512262513987482901961) (289474747112148060294126498325040592200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (289474747112148060294126498325040592200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((942929679552 : Int)-1) * 289474747112148060294126498325040592200000000 < (248250517445440128896184512262513987482901961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105628238988161320309123161080754005132468735 rfl
  have hInt18 : (248250517445440128896184512262513987482901961 : Int) * 1099511627776 ≤ (942929679552 : Int) * 289474747112148060294126498325040592200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183846508123986739985003337244286587067531264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK)) = N3.frac (942929679552) 1099511627776 := root129_rup_cert (942929679552 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F00LogUp = N3.frac (14733276243) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (942929679552 : Int) * 17179869184 = (14733276243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082F00LogArgument / pow2z q11EdgeS004G026082F00LogK)) = q11EdgeS004G026082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F00LogY_exact : logCoordinate q11EdgeS004G026082F00LogDown = q11EdgeS004G026082F00LogY := by
  have hBridge1 : q11EdgeS004G026082F00LogDown = N3.frac (942929679551) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((942929679551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-156581948225 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082F00LogDown - (1 : Rat)) = N3.frac (-156581948225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((942929679551 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2042441307327 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082F00LogDown + (1 : Rat)) = N3.frac (2042441307327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-156581948225 : Int) * 1099511627776 * (2042441307327 : Int) = (-156581948225 : Int) * 1099511627776 * (2042441307327 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082F00LogDown - (1 : Rat)) / (q11EdgeS004G026082F00LogDown + (1 : Rat))) = N3.frac (-156581948225) (2042441307327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082F00LogDown = ((q11EdgeS004G026082F00LogDown - (1 : Rat)) / (q11EdgeS004G026082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082F00LogDown = N3.frac (-156581948225) (2042441307327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt23 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-156581948225 : Int) * 2042441307327 = (-156581948225 : Int) * 2042441307327 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082F00LogDown = q11EdgeS004G026082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082F00LogH0 : Rat := ((3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124 : Rat) / 3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999)
def q11EdgeS004G026082F00LogH1 : Rat := ((288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277 : Rat) / 863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831)
def q11EdgeS004G026082F00LogH2 : Rat := ((207898914452479077149597885835607598897974786288328713511479817936171148064 : Rat) / 1035129002574802376789832421144382148377112686316546511294520679132366162195)
def q11EdgeS004G026082F00LogH3 : Rat := ((7122255215099604648835274433423993954472711073813 : Rat) / 49627831851392021392426885984535373028493207659191)
def q11EdgeS004G026082F00LogH4 : Rat := ((569233241866929663315924 : Rat) / 5098581270292430389192691)
def q11EdgeS004G026082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F00LogP1 : Rat := ((24517906509936580650625 : Rat) / 4171566493875624863884929)
def q11EdgeS004G026082F00LogP2 : Rat := ((601127739629990560742201468151375148312890625 : Rat) / 17401967012825773735006830150421494438562553335041)
def q11EdgeS004G026082F00LogP3 : Rat := ((14738393720777607430321173403120496580057506575687921097636962890625 : Rat) / 72593462518232893956689546417917709106966344235186378714161190484607497089)
def q11EdgeS004G026082F00LogP4 : Rat := ((361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625 : Rat) / 302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681)
def q11EdgeS004G026082F00LogP5 : Rat := ((8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625 : Rat) / 1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649)
def q11EdgeS004G026082F00LogP6 : Rat := ((217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625 : Rat) / 5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921)
theorem q11EdgeS004G026082F00LogH6_exact : hsum (q11EdgeS004G026082F00LogY ^ 2) 6 0 = q11EdgeS004G026082F00LogH6 := by
  have hBridge1 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt2 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge6 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge8 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082F00LogH5_exact : hsum (q11EdgeS004G026082F00LogY ^ 2) 5 1 = q11EdgeS004G026082F00LogH5 := by
  have hBridge1 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt2 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge6 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge8 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24517906509936580650625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4171566493875624863884929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH6)) = q11EdgeS004G026082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 5 0 q11EdgeS004G026082F00LogH6 q11EdgeS004G026082F00LogH5 q11EdgeS004G026082F00LogH6_exact hBridge32
theorem q11EdgeS004G026082F00LogH4_exact : hsum (q11EdgeS004G026082F00LogY ^ 2) 4 2 = q11EdgeS004G026082F00LogH4 := by
  have hBridge1 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt2 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge6 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge8 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogH4 = N3.frac (569233241866929663315924) (5098581270292430389192691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45887231432631873502734219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24517906509936580650625 : Int) * (1 : Int) * (45887231432631873502734219 : Int) = (24517906509936580650625 : Int) * 4171566493875624863884929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH5) = N3.frac (24517906509936580650625) (45887231432631873502734219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45887231432631873502734219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5098581270292430389192691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45887231432631873502734219 + (24517906509936580650625 : Int) * 9) * (5098581270292430389192691 : Int) = (569233241866929663315924 : Int) * 9 * 45887231432631873502734219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH5)) = N3.frac (569233241866929663315924) (5098581270292430389192691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5098581270292430389192691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5098581270292430389192691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (569233241866929663315924 : Int) * 5098581270292430389192691 = (569233241866929663315924 : Int) * 5098581270292430389192691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH5)) = q11EdgeS004G026082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 4 1 q11EdgeS004G026082F00LogH5 q11EdgeS004G026082F00LogH4 q11EdgeS004G026082F00LogH5_exact hBridge32
theorem q11EdgeS004G026082F00LogH3_exact : hsum (q11EdgeS004G026082F00LogY ^ 2) 3 3 = q11EdgeS004G026082F00LogH3 := by
  have hBridge1 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt2 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge6 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge8 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogH3 = N3.frac (7122255215099604648835274433423993954472711073813) (49627831851392021392426885984535373028493207659191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F00LogH4 = N3.frac (569233241866929663315924) (5098581270292430389192691) := rfl
  have hInt19 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5098581270292430389192691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7089690264484574484632412283505053289784743951313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24517906509936580650625 : Int) * (569233241866929663315924 : Int) * (7089690264484574484632412283505053289784743951313 : Int) = (4652135802147166314694592845562952098281017500 : Int) * 4171566493875624863884929 * 5098581270292430389192691 := rfl
  have hBridge23 : ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH4) = N3.frac (4652135802147166314694592845562952098281017500) (7089690264484574484632412283505053289784743951313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7089690264484574484632412283505053289784743951313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49627831851392021392426885984535373028493207659191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7089690264484574484632412283505053289784743951313 + (4652135802147166314694592845562952098281017500 : Int) * 7) * (49627831851392021392426885984535373028493207659191 : Int) = (7122255215099604648835274433423993954472711073813 : Int) * 7 * 7089690264484574484632412283505053289784743951313 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH4)) = N3.frac (7122255215099604648835274433423993954472711073813) (49627831851392021392426885984535373028493207659191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49627831851392021392426885984535373028493207659191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49627831851392021392426885984535373028493207659191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7122255215099604648835274433423993954472711073813 : Int) * 49627831851392021392426885984535373028493207659191 = (7122255215099604648835274433423993954472711073813 : Int) * 49627831851392021392426885984535373028493207659191 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH4)) = q11EdgeS004G026082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 3 2 q11EdgeS004G026082F00LogH4 q11EdgeS004G026082F00LogH3 q11EdgeS004G026082F00LogH4_exact hBridge32
theorem q11EdgeS004G026082F00LogH2_exact : hsum (q11EdgeS004G026082F00LogY ^ 2) 2 4 = q11EdgeS004G026082F00LogH2 := by
  have hBridge1 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt2 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge6 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge8 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogH2 = N3.frac (207898914452479077149597885835607598897974786288328713511479817936171148064) (1035129002574802376789832421144382148377112686316546511294520679132366162195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F00LogH3 = N3.frac (7122255215099604648835274433423993954472711073813) (49627831851392021392426885984535373028493207659191) := rfl
  have hInt19 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49627831851392021392426885984535373028493207659191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207025800514960475357966484228876429675422537263309302258904135826473232439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24517906509936580650625 : Int) * (7122255215099604648835274433423993954472711073813 : Int) * (207025800514960475357966484228876429675422537263309302258904135826473232439 : Int) = (174622787503720358326280321346233844510449805003882250515136421939583125 : Int) * 4171566493875624863884929 * 49627831851392021392426885984535373028493207659191 := rfl
  have hBridge23 : ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH3) = N3.frac (174622787503720358326280321346233844510449805003882250515136421939583125) (207025800514960475357966484228876429675422537263309302258904135826473232439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207025800514960475357966484228876429675422537263309302258904135826473232439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1035129002574802376789832421144382148377112686316546511294520679132366162195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207025800514960475357966484228876429675422537263309302258904135826473232439 + (174622787503720358326280321346233844510449805003882250515136421939583125 : Int) * 5) * (1035129002574802376789832421144382148377112686316546511294520679132366162195 : Int) = (207898914452479077149597885835607598897974786288328713511479817936171148064 : Int) * 5 * 207025800514960475357966484228876429675422537263309302258904135826473232439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH3)) = N3.frac (207898914452479077149597885835607598897974786288328713511479817936171148064) (1035129002574802376789832421144382148377112686316546511294520679132366162195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1035129002574802376789832421144382148377112686316546511294520679132366162195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1035129002574802376789832421144382148377112686316546511294520679132366162195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207898914452479077149597885835607598897974786288328713511479817936171148064 : Int) * 1035129002574802376789832421144382148377112686316546511294520679132366162195 = (207898914452479077149597885835607598897974786288328713511479817936171148064 : Int) * 1035129002574802376789832421144382148377112686316546511294520679132366162195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH3)) = q11EdgeS004G026082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 2 3 q11EdgeS004G026082F00LogH3 q11EdgeS004G026082F00LogH2 q11EdgeS004G026082F00LogH3_exact hBridge32
theorem q11EdgeS004G026082F00LogH1_exact : hsum (q11EdgeS004G026082F00LogY ^ 2) 1 5 = q11EdgeS004G026082F00LogH1 := by
  have hBridge1 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt2 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge6 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge8 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogH1 = N3.frac (288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277) (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F00LogH2 = N3.frac (207898914452479077149597885835607598897974786288328713511479817936171148064) (1035129002574802376789832421144382148377112686316546511294520679132366162195) := rfl
  have hInt19 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1035129002574802376789832421144382148377112686316546511294520679132366162195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24517906509936580650625 : Int) * (207898914452479077149597885835607598897974786288328713511479817936171148064 : Int) * (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) = (1019449229612637007478914648316490482272711015284911554814295101948767306789112813430226865828000 : Int) * 4171566493875624863884929 * 1035129002574802376789832421144382148377112686316546511294520679132366162195 := rfl
  have hBridge23 : ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH2) = N3.frac (1019449229612637007478914648316490482272711015284911554814295101948767306789112813430226865828000) (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 + (1019449229612637007478914648316490482272711015284911554814295101948767306789112813430226865828000 : Int) * 3) * (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) = (288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277 : Int) * 3 * 863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH2)) = N3.frac (288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277) (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277 : Int) * 863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 = (288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277 : Int) * 863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH2)) = q11EdgeS004G026082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 1 4 q11EdgeS004G026082F00LogH2 q11EdgeS004G026082F00LogH1 q11EdgeS004G026082F00LogH2_exact hBridge32
theorem q11EdgeS004G026082F00LogH0_exact : hsum (q11EdgeS004G026082F00LogY ^ 2) 0 6 = q11EdgeS004G026082F00LogH0 := by
  have hBridge1 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt2 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge6 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge8 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F00LogH0 = N3.frac (3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124) (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F00LogH1 = N3.frac (288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277) (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831) := rfl
  have hInt19 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24517906509936580650625 : Int) * (288893413494942037880554213493593688575944387470388707319145394137881487575386399602547447521165277 : Int) * (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) = (7083061703405439810301734684526789188246880969498112956081004552673152860455797939597871324436044190029894011590818348125 : Int) * 4171566493875624863884929 * 863621892795988202619225896535831594281015029365311387292993297107798160805791860367351661966011831 := rfl
  have hBridge23 : ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH1) = N3.frac (7083061703405439810301734684526789188246880969498112956081004552673152860455797939597871324436044190029894011590818348125) (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 + (7083061703405439810301734684526789188246880969498112956081004552673152860455797939597871324436044190029894011590818348125 : Int) * 1) * (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) = (3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124 : Int) * 1 * 3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH1)) = N3.frac (3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124) (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124 : Int) * 3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 = (3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124 : Int) * 3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F00LogY ^ 2) * q11EdgeS004G026082F00LogH1)) = q11EdgeS004G026082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 0 5 q11EdgeS004G026082F00LogH1 q11EdgeS004G026082F00LogH0 q11EdgeS004G026082F00LogH1_exact hBridge32
theorem q11EdgeS004G026082F00LogP0_exact : (q11EdgeS004G026082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F00LogP0 := by
  have hBridge1 : q11EdgeS004G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082F00LogP1_exact : (q11EdgeS004G026082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F00LogP1 := by
  have hBridge1 : q11EdgeS004G026082F00LogP1 = N3.frac (24517906509936580650625) (4171566493875624863884929) := rfl
  have hBridge2 : q11EdgeS004G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt4 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge8 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge10 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24517906509936580650625 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 1 * 4171566493875624863884929 := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogP0 * (q11EdgeS004G026082F00LogY ^ 2)) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24517906509936580650625 : Int) * 4171566493875624863884929 = (24517906509936580650625 : Int) * 4171566493875624863884929 := rfl
  have hBridge19 : (q11EdgeS004G026082F00LogP0 * (q11EdgeS004G026082F00LogY ^ 2)) = q11EdgeS004G026082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 0 q11EdgeS004G026082F00LogP0 q11EdgeS004G026082F00LogP1 q11EdgeS004G026082F00LogP0_exact hBridge19
theorem q11EdgeS004G026082F00LogP2_exact : (q11EdgeS004G026082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F00LogP2 := by
  have hBridge1 : q11EdgeS004G026082F00LogP2 = N3.frac (601127739629990560742201468151375148312890625) (17401967012825773735006830150421494438562553335041) := rfl
  have hBridge2 : q11EdgeS004G026082F00LogP1 = N3.frac (24517906509936580650625) (4171566493875624863884929) := rfl
  have hBridge3 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt4 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge8 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge10 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge9.trans hBridge8
  have hInt11 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17401967012825773735006830150421494438562553335041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24517906509936580650625 : Int) * (24517906509936580650625 : Int) * (17401967012825773735006830150421494438562553335041 : Int) = (601127739629990560742201468151375148312890625 : Int) * 4171566493875624863884929 * 4171566493875624863884929 := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogP1 * (q11EdgeS004G026082F00LogY ^ 2)) = N3.frac (601127739629990560742201468151375148312890625) (17401967012825773735006830150421494438562553335041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17401967012825773735006830150421494438562553335041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17401967012825773735006830150421494438562553335041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601127739629990560742201468151375148312890625 : Int) * 17401967012825773735006830150421494438562553335041 = (601127739629990560742201468151375148312890625 : Int) * 17401967012825773735006830150421494438562553335041 := rfl
  have hBridge19 : (q11EdgeS004G026082F00LogP1 * (q11EdgeS004G026082F00LogY ^ 2)) = q11EdgeS004G026082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 1 q11EdgeS004G026082F00LogP1 q11EdgeS004G026082F00LogP2 q11EdgeS004G026082F00LogP1_exact hBridge19
theorem q11EdgeS004G026082F00LogP3_exact : (q11EdgeS004G026082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F00LogP3 := by
  have hBridge1 : q11EdgeS004G026082F00LogP3 = N3.frac (14738393720777607430321173403120496580057506575687921097636962890625) (72593462518232893956689546417917709106966344235186378714161190484607497089) := rfl
  have hBridge2 : q11EdgeS004G026082F00LogP2 = N3.frac (601127739629990560742201468151375148312890625) (17401967012825773735006830150421494438562553335041) := rfl
  have hBridge3 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt4 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge8 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge10 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge9.trans hBridge8
  have hInt11 : (17401967012825773735006830150421494438562553335041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72593462518232893956689546417917709106966344235186378714161190484607497089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601127739629990560742201468151375148312890625 : Int) * (24517906509936580650625 : Int) * (72593462518232893956689546417917709106966344235186378714161190484607497089 : Int) = (14738393720777607430321173403120496580057506575687921097636962890625 : Int) * 17401967012825773735006830150421494438562553335041 * 4171566493875624863884929 := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogP2 * (q11EdgeS004G026082F00LogY ^ 2)) = N3.frac (14738393720777607430321173403120496580057506575687921097636962890625) (72593462518232893956689546417917709106966344235186378714161190484607497089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72593462518232893956689546417917709106966344235186378714161190484607497089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72593462518232893956689546417917709106966344235186378714161190484607497089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14738393720777607430321173403120496580057506575687921097636962890625 : Int) * 72593462518232893956689546417917709106966344235186378714161190484607497089 = (14738393720777607430321173403120496580057506575687921097636962890625 : Int) * 72593462518232893956689546417917709106966344235186378714161190484607497089 := rfl
  have hBridge19 : (q11EdgeS004G026082F00LogP2 * (q11EdgeS004G026082F00LogY ^ 2)) = q11EdgeS004G026082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 2 q11EdgeS004G026082F00LogP2 q11EdgeS004G026082F00LogP3 q11EdgeS004G026082F00LogP2_exact hBridge19
theorem q11EdgeS004G026082F00LogP4_exact : (q11EdgeS004G026082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F00LogP4 := by
  have hBridge1 : q11EdgeS004G026082F00LogP4 = N3.frac (361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625) (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681) := rfl
  have hBridge2 : q11EdgeS004G026082F00LogP3 = N3.frac (14738393720777607430321173403120496580057506575687921097636962890625) (72593462518232893956689546417917709106966344235186378714161190484607497089) := rfl
  have hBridge3 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt4 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge8 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge10 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge9.trans hBridge8
  have hInt11 : (72593462518232893956689546417917709106966344235186378714161190484607497089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14738393720777607430321173403120496580057506575687921097636962890625 : Int) * (24517906509936580650625 : Int) * (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 : Int) = (361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625 : Int) * 72593462518232893956689546417917709106966344235186378714161190484607497089 * 4171566493875624863884929 := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogP3 * (q11EdgeS004G026082F00LogY ^ 2)) = N3.frac (361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625) (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625 : Int) * 302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 = (361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625 : Int) * 302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 := rfl
  have hBridge19 : (q11EdgeS004G026082F00LogP3 * (q11EdgeS004G026082F00LogY ^ 2)) = q11EdgeS004G026082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 3 q11EdgeS004G026082F00LogP3 q11EdgeS004G026082F00LogP4 q11EdgeS004G026082F00LogP3_exact hBridge19
theorem q11EdgeS004G026082F00LogP5_exact : (q11EdgeS004G026082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F00LogP5 := by
  have hBridge1 : q11EdgeS004G026082F00LogP5 = N3.frac (8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625) (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649) := rfl
  have hBridge2 : q11EdgeS004G026082F00LogP4 = N3.frac (361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625) (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681) := rfl
  have hBridge3 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt4 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge8 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge10 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge9.trans hBridge8
  have hInt11 : (302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361354559352661724137491567488906742950112220158592528741004725923624633432275543212890625 : Int) * (24517906509936580650625 : Int) * (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 : Int) = (8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625 : Int) * 302828455915476382736611678006070818773862412894329966972867779505331822620212730258681751598471681 * 4171566493875624863884929 := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogP4 * (q11EdgeS004G026082F00LogY ^ 2)) = N3.frac (8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625) (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625 : Int) * 1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 = (8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625 : Int) * 1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 := rfl
  have hBridge19 : (q11EdgeS004G026082F00LogP4 * (q11EdgeS004G026082F00LogY ^ 2)) = q11EdgeS004G026082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 4 q11EdgeS004G026082F00LogP4 q11EdgeS004G026082F00LogP5 q11EdgeS004G026082F00LogP4_exact hBridge19
theorem q11EdgeS004G026082F00LogP6_exact : (q11EdgeS004G026082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F00LogP6 := by
  have hBridge1 : q11EdgeS004G026082F00LogP6 = N3.frac (217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625) (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921) := rfl
  have hBridge2 : q11EdgeS004G026082F00LogP5 = N3.frac (8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625) (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649) := rfl
  have hBridge3 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hInt4 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge8 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge10 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge9.trans hBridge8
  have hInt11 : (1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8859657303147889401010593009887105537504757639688962507770747176175111655223675714859119582529182529449462890625 : Int) * (24517906509936580650625 : Int) * (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 : Int) = (217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625 : Int) * 1263269040089093043848365150200937843719112695285513386767994271091332743578902186280401874741830048948081513445288649195649 * 4171566493875624863884929 := rfl
  have hBridge15 : (q11EdgeS004G026082F00LogP5 * (q11EdgeS004G026082F00LogY ^ 2)) = N3.frac (217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625) (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625 : Int) * 5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 = (217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625 : Int) * 5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 := rfl
  have hBridge19 : (q11EdgeS004G026082F00LogP5 * (q11EdgeS004G026082F00LogY ^ 2)) = q11EdgeS004G026082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00LogY ^ 2) 5 q11EdgeS004G026082F00LogP5 q11EdgeS004G026082F00LogP6 q11EdgeS004G026082F00LogP5_exact hBridge19
def q11EdgeS004G026082F00LogPositive : QI := ⟨((1058726269285 : Rat) / 549755813888), ((529363134643 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082F00LogPositive_exact : logPos q11EdgeS004G026082F00LogArgument q11EdgeS004G026082F00LogK = q11EdgeS004G026082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082F00LogArgument q11EdgeS004G026082F00LogK q11EdgeS004G026082F00LogDown q11EdgeS004G026082F00LogUp q11EdgeS004G026082F00LogY q11EdgeS004G026082F00LogH0 q11EdgeS004G026082F00LogP6 q11EdgeS004G026082F00LogPositive
    q11EdgeS004G026082F00LogDown_exact q11EdgeS004G026082F00LogUp_exact q11EdgeS004G026082F00LogY_exact q11EdgeS004G026082F00LogH0_exact q11EdgeS004G026082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F00LogDown = N3.frac (942929679551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082F00LogUp = N3.frac (14733276243) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G026082F00LogY = N3.frac (-156581948225) (2042441307327) := rfl
  have hBridge7 : q11EdgeS004G026082F00LogH0 = N3.frac (3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124) (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999) := rfl
  have hBridge8 : q11EdgeS004G026082F00LogP6 = N3.frac (217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625) (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (942929679551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942929679550 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2042441307327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042441307326 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-156581948225 : Int) * 1 < (0 : Int) * 2042441307327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156581948224 rfl
  have hBridge16 : q11EdgeS004G026082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082F00LogY) = N3.frac (156581948225) (2042441307327) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-156581948225) (2042441307327))
  have hInt18 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-156581948225 : Int) * (3609739213068596713007491237109423602757568271228184438183323925813140606770658329183706921514099517116040136059265854943124 : Int) * (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 : Int) = (-565219998566459253889544176926208965226578522272354332860371940010076923514008306949408203698094869196561297901453921630214602487754900 : Int) * 2042441307327 * 3602656151365191273197189502424896813569321390258686325227242921260467453910202531244109050189663472926010242047675036594999 := rfl
  have hBridge22 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0) = N3.frac (-565219998566459253889544176926208965226578522272354332860371940010076923514008306949408203698094869196561297901453921630214602487754900) (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-565219998566459253889544176926208965226578522272354332860371940010076923514008306949408203698094869196561297901453921630214602487754900 : Int) * (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 : Int) = (-1130439997132918507779088353852417930453157044544708665720743880020153847028016613898816407396189738393122595802907843260429204975509800 : Int) * 1 * 7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) = N3.frac (-1130439997132918507779088353852417930453157044544708665720743880020153847028016613898816407396189738393122595802907843260429204975509800) (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10763279260506497759259800614577464273875505304131504527118206559450831928126285796008932303712655648866391744433849057611067702533041437165370169558629570719167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156581948225 : Int) * (217220249468656807335946512650855008946874983314711736853942193098696297784014790233231046911428373220057930549089803755283355712890625 : Int) * (10763279260506497759259800614577464273875505304131504527118206559450831928126285796008932303712655648866391744433849057611067702533041437165370169558629570719167 : Int) = (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625 : Int) * 2042441307327 * 5269810800386084057755276846098123271652681569224195901939763549600267288075856758418041113242112961651054585713955210406741126847978054865143473921 := rfl
  have hBridge32 : ((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) = N3.frac (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625) (10763279260506497759259800614577464273875505304131504527118206559450831928126285796008932303712655648866391744433849057611067702533041437165370169558629570719167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2042441307327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-156581948225 : Int) * (-156581948225 : Int) * (4171566493875624863884929 : Int) = (24517906509936580650625 : Int) * 2042441307327 * 2042441307327 := rfl
  have hBridge37 : (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) = N3.frac (24517906509936580650625) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082F00LogY ^ 2) = (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogY) := pow_two q11EdgeS004G026082F00LogY
  have hBridge39 : (q11EdgeS004G026082F00LogY ^ 2) = N3.frac (24517906509936580650625) (4171566493875624863884929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4171566493875624863884929 - (24517906509936580650625 : Int) * 1) * (4171566493875624863884929 : Int) = (4147048587365688283234304 : Int) * 1 * 4171566493875624863884929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2)) = N3.frac (4147048587365688283234304) (4171566493875624863884929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10763279260506497759259800614577464273875505304131504527118206559450831928126285796008932303712655648866391744433849057611067702533041437165370169558629570719167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4171566493875624863884929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10700019313664738124673884905709331737482182205560268317942382366509897626387933523431305607756071203284987900269702256891376194170304545580499025111928948129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4147048587365688283234304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625 : Int) * 4171566493875624863884929 * (10700019313664738124673884905709331737482182205560268317942382366509897626387933523431305607756071203284987900269702256891376194170304545580499025111928948129792 : Int) = (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625 : Int) * 10763279260506497759259800614577464273875505304131504527118206559450831928126285796008932303712655648866391744433849057611067702533041437165370169558629570719167 * (4147048587365688283234304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))) = N3.frac (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625) (10700019313664738124673884905709331737482182205560268317942382366509897626387933523431305607756071203284987900269702256891376194170304545580499025111928948129792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10700019313664738124673884905709331737482182205560268317942382366509897626387933523431305607756071203284987900269702256891376194170304545580499025111928948129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625 : Int) * (5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 : Int) = (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625 : Int) * 1 * 10700019313664738124673884905709331737482182205560268317942382366509897626387933523431305607756071203284987900269702256891376194170304545580499025111928948129792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2)))) = N3.frac (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625) (5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G026082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G026082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G026082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((14733276243 : Int) * 1099511627776 - (942929679551 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G026082F00LogUp - q11EdgeS004G026082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (942929679551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (942929679551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (942929679551 : Int) = (1 : Int) * 1099511627776 * (942929679551 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082F00LogUp - q11EdgeS004G026082F00LogDown) / q11EdgeS004G026082F00LogDown) = N3.frac (1) (942929679551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1130439997132918507779088353852417930453157044544708665720743880020153847028016613898816407396189738393122595802907843260429204975509800 : Int) * 5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 - (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625 : Int) * 7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673) * (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) = (-63287859508361141528030553163983066132866031516215282297962364803539303124443660858361665217589092388778909563760322775853679070706812677519693330963726367997325 : Int) * 7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 * 5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) = N3.frac (-63287859508361141528030553163983066132866031516215282297962364803539303124443660858361665217589092388778909563760322775853679070706812677519693330963726367997325) (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-63287859508361141528030553163983066132866031516215282297962364803539303124443660858361665217589092388778909563760322775853679070706812677519693330963726367997325 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992) * (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 : Int) = (378293814568359013868829953645525925532573592755839217370977205918943183228234161093865115830059682193163075710896072725675592269766439280577073491254686735558956634715183366671 : Int) * 411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) + ((q11EdgeS004G026082F00LogK : Rat) * L2.lo)) = N3.frac (378293814568359013868829953645525925532573592755839217370977205918943183228234161093865115830059682193163075710896072725675592269766439280577073491254686735558956634715183366671) (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1130439997132918507779088353852417930453157044544708665720743880020153847028016613898816407396189738393122595802907843260429204975509800 : Int) * 5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 + (34012769855722803966570977025265486512901490412931932060863800866923016014615786116934019461947823696339087412738225472485188974440097808837890625 : Int) * 7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673) * (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) = (-63287859508355903561472771852172214202404140631292295468438773286001930099110154713895414386527084549781769598911086556392117383984049958417629555901165332841075 : Int) * 7358213739643979659830279342394866884539601373460176460814747532455035669247489175977562652236728520945179428710045107203952324190257673 * 5350009656832369062336942452854665868741091102780134158971191183254948813193966761715652803878035601642493950134851128445688097085152272790249512555964474064896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) = N3.frac (-63287859508355903561472771852172214202404140631292295468438773286001930099110154713895414386527084549781769598911086556392117383984049958417629555901165332841075) (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (942929679551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-63287859508355903561472771852172214202404140631292295468438773286001930099110154713895414386527084549781769598911086556392117383984049958417629555901165332841075 : Int) * 942929679551 + (1 : Int) * 411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992) * (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) = (-63287859507919019716887189113893288441623074816836478820897535635081028525225964468351402174607562885079822823009784842631163326021863048042108607442465720877683 : Int) * 411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 * 942929679551 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) + ((q11EdgeS004G026082F00LogUp - q11EdgeS004G026082F00LogDown) / q11EdgeS004G026082F00LogDown)) = N3.frac (-63287859507919019716887189113893288441623074816836478820897535635081028525225964468351402174607562885079822823009784842631163326021863048042108607442465720877683) (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-63287859507919019716887189113893288441623074816836478820897535635081028525225964468351402174607562885079822823009784842631163326021863048042108607442465720877683 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992) * (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 : Int) = (378293814568569833977424474348278065074506075668850878563272290497076044170092472534019265943560914257245890184261076386450744403310455279488234281673278626911700564292261133809 : Int) * 411950743576092417799944568869809271893064014914070330240781721110631058615935440652105265898608741326472034160383536890317983475556725004849212466809264502996992 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) + ((q11EdgeS004G026082F00LogUp - q11EdgeS004G026082F00LogDown) / q11EdgeS004G026082F00LogDown)) + ((q11EdgeS004G026082F00LogK : Rat) * L2.hi)) = N3.frac (378293814568569833977424474348278065074506075668850878563272290497076044170092472534019265943560914257245890184261076386450744403310455279488234281673278626911700564292261133809) (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2117452538570 : Int) * 196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 ≤ (378293814568359013868829953645525925532573592755839217370977205918943183228234161093865115830059682193163075710896072725675592269766439280577073491254686735558956634715183366671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112569309435711714325553572815377628452156968055490730371586832412520788544785737703847046661091677480974548317037923032529999950082027632152906774870503931886293630751076253696 rfl
  have hInt115 : (378293814568359013868829953645525925532573592755839217370977205918943183228234161093865115830059682193163075710896072725675592269766439280577073491254686735558956634715183366671 : Int) * 1099511627776 < ((2117452538570 : Int)+1) * 196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83864112450776445712414380327651237311060965081482808141969515010379916132765265109542381429294113022752427200417910827065290937539243980419387682950991364113706369248923746303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) + ((q11EdgeS004G026082F00LogK : Rat) * L2.lo))) = N3.frac (2117452538570) 1099511627776 := root129_rdn_cert (2117452538570 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2117452538572 : Int)-1) * 196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 < (378293814568569833977424474348278065074506075668850878563272290497076044170092472534019265943560914257245890184261076386450744403310455279488234281673278626911700564292261133809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147935048317898099725122010489228059063696842928694585684486673968104589785887134548052439931925573054214944050668533459955071769457800306393367192139025249281780633992937078783 rfl
  have hInt119 : (378293814568569833977424474348278065074506075668850878563272290497076044170092472534019265943560914257245890184261076386450744403310455279488234281673278626911700564292261133809 : Int) * 1099511627776 ≤ (2117452538572 : Int) * 196433421886488160037967953143028865763217933136973538513556347422900704677551002813389428090385790503726975517455833859595290887621271612572294457821495296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48498373568590060312845942653800806699521090208278952829069673454796114891663868265336988158460217449512031466787300399640219118163471306178927265682470046718219366007062921216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) + ((q11EdgeS004G026082F00LogUp - q11EdgeS004G026082F00LogDown) / q11EdgeS004G026082F00LogDown)) + ((q11EdgeS004G026082F00LogK : Rat) * L2.hi))) = N3.frac (2117452538572) 1099511627776 := root129_rup_cert (2117452538572 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082F00LogPositive.lo = N3.frac (1058726269285) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G026082F00LogPositive.hi = N3.frac (529363134643) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2117452538570 : Int) * 549755813888 = (1058726269285 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) + ((q11EdgeS004G026082F00LogK : Rat) * L2.lo))) = q11EdgeS004G026082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2117452538572 : Int) * 274877906944 = (529363134643 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082F00LogY * q11EdgeS004G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F00LogY) * q11EdgeS004G026082F00LogP6) / ((1 : Rat) - (q11EdgeS004G026082F00LogY ^ 2))))) + ((q11EdgeS004G026082F00LogUp - q11EdgeS004G026082F00LogDown) / q11EdgeS004G026082F00LogDown)) + ((q11EdgeS004G026082F00LogK : Rat) * L2.hi))) = q11EdgeS004G026082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082F00LogValue : QI := ⟨((1058726269285 : Rat) / 549755813888), ((529363134643 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082F00LogValue_exact : logI q11EdgeS004G026082F00LogArgument = q11EdgeS004G026082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082F00LogArgument q11EdgeS004G026082F00LogK q11EdgeS004G026082F00LogPositive q11EdgeS004G026082F00LogValue q11EdgeS004G026082F00LogK_exact q11EdgeS004G026082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F00LogArgument = N3.frac (248250517445440128896184512262513987482901961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (248250517445440128896184512262513987482901961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248250517445440128896184512262513987482901960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F00LogPositive.lo = N3.frac (1058726269285) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G026082F00LogPositive.hi = N3.frac (529363134643) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G026082F00LogValue.lo = N3.frac (1058726269285) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G026082F00LogValue.hi = N3.frac (529363134643) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1058726269285 : Int) * 549755813888 = (1058726269285 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G026082F00LogPositive.lo = q11EdgeS004G026082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (529363134643 : Int) * 274877906944 = (529363134643 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G026082F00LogPositive.hi = q11EdgeS004G026082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082F00AtanMagnitude : Rat := ((14887166748253103666781 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082F00AtanReduced : Rat := ((5159727091150000000000 : Rat) / 14887166748253103666781)
def q11EdgeS004G026082F00AtanRatio : Rat := ((5751741616346896333219 : Rat) / 64708394084162414667124)
def q11EdgeS004G026082F00AtanDown : Rat := ((97732402057 : Rat) / 1099511627776)
def q11EdgeS004G026082F00AtanUp : Rat := ((48866201029 : Rat) / 549755813888)
def q11EdgeS004G026082F00AtanIndex : Nat := 1
theorem q11EdgeS004G026082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082F00AtanArgument = q11EdgeS004G026082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082F00AtanArgument = N3.frac (14887166748253103666781) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (14887166748253103666781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14887166748253103666781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082F00AtanMagnitude = N3.frac (14887166748253103666781) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14887166748253103666781 : Int) * 5159727091150000000000 = (14887166748253103666781 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082F00AtanArgument = q11EdgeS004G026082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082F00AtanMagnitude = q11EdgeS004G026082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G026082F00AtanMagnitude = N3.frac (14887166748253103666781) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (14887166748253103666781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9727439657103103666780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (14887166748253103666781 : Int) = (5159727091150000000000 : Int) * 1 * (14887166748253103666781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082F00AtanMagnitude) = N3.frac (5159727091150000000000) (14887166748253103666781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082F00AtanReduced = N3.frac (5159727091150000000000) (14887166748253103666781) := rfl
  have hInt14 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 14887166748253103666781 = (5159727091150000000000 : Int) * 14887166748253103666781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082F00AtanMagnitude) = q11EdgeS004G026082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082F00AtanIndex_exact : atIdx q11EdgeS004G026082F00AtanReduced = q11EdgeS004G026082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G026082F00AtanReduced = N3.frac (5159727091150000000000) (14887166748253103666781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14887166748253103666781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14887166748253103666780 rfl
  have hInt12 : (1 : Int) * 14887166748253103666781 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26390649980946896333219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14887166748253103666781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14887166748253103666780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5159727091150000000000 : Int) * 8 < (3 : Int) * 14887166748253103666781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3383683515559311000342 rfl
  have hBridge25 : q11EdgeS004G026082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G026082F00AtanIndex]
theorem q11EdgeS004G026082F00AtanRatio_exact : (q11EdgeS004G026082F00AtanReduced - (q11EdgeS004G026082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082F00AtanReduced * ((q11EdgeS004G026082F00AtanIndex : Rat) / 4)) = q11EdgeS004G026082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G026082F00AtanReduced = N3.frac (5159727091150000000000) (14887166748253103666781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G026082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G026082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59548666993012414667124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 4 - (1 : Int) * 14887166748253103666781) * (59548666993012414667124 : Int) = (5751741616346896333219 : Int) * 14887166748253103666781 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082F00AtanReduced - ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5751741616346896333219) (59548666993012414667124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (14887166748253103666781 : Int) = (1289931772787500000000 : Int) * 14887166748253103666781 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082F00AtanReduced * ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1289931772787500000000) (14887166748253103666781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14887166748253103666781 + (1289931772787500000000 : Int) * 1) * (14887166748253103666781 : Int) = (16177098521040603666781 : Int) * 1 * 14887166748253103666781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082F00AtanReduced * ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16177098521040603666781) (14887166748253103666781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59548666993012414667124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14887166748253103666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64708394084162414667124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16177098521040603666781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5751741616346896333219 : Int) * 14887166748253103666781 * (64708394084162414667124 : Int) = (5751741616346896333219 : Int) * 59548666993012414667124 * (16177098521040603666781 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082F00AtanReduced - ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F00AtanReduced * ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5751741616346896333219) (64708394084162414667124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082F00AtanRatio = N3.frac (5751741616346896333219) (64708394084162414667124) := rfl
  have hInt35 : (64708394084162414667124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (64708394084162414667124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5751741616346896333219 : Int) * 64708394084162414667124 = (5751741616346896333219 : Int) * 64708394084162414667124 := rfl
  have hBridge38 : ((q11EdgeS004G026082F00AtanReduced - ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F00AtanReduced * ((q11EdgeS004G026082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082F00AtanDown_exact : rdn q11EdgeS004G026082F00AtanRatio = q11EdgeS004G026082F00AtanDown := by
  have hBridge1 : q11EdgeS004G026082F00AtanRatio = N3.frac (5751741616346896333219) (64708394084162414667124) := rfl
  have hInt2 : 0 < (64708394084162414667124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97732402057 : Int) * 64708394084162414667124 ≤ (5751741616346896333219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40375871687831804016876 rfl
  have hInt4 : (5751741616346896333219 : Int) * 1099511627776 < ((97732402057 : Int)+1) * 64708394084162414667124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24332522396330610650247 rfl
  have hBridge5 : (rdn q11EdgeS004G026082F00AtanRatio) = N3.frac (97732402057) 1099511627776 := root129_rdn_cert (97732402057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97732402057 : Int) * 1099511627776 = (97732402057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082F00AtanRatio) = q11EdgeS004G026082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082F00AtanUp_exact : rup q11EdgeS004G026082F00AtanRatio = q11EdgeS004G026082F00AtanUp := by
  have hBridge1 : q11EdgeS004G026082F00AtanRatio = N3.frac (5751741616346896333219) (64708394084162414667124) := rfl
  have hInt2 : 0 < (64708394084162414667124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97732402058 : Int)-1) * 64708394084162414667124 < (5751741616346896333219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40375871687831804016875 rfl
  have hInt4 : (5751741616346896333219 : Int) * 1099511627776 ≤ (97732402058 : Int) * 64708394084162414667124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24332522396330610650248 rfl
  have hBridge5 : (rup q11EdgeS004G026082F00AtanRatio) = N3.frac (97732402058) 1099511627776 := root129_rup_cert (97732402058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F00AtanUp = N3.frac (48866201029) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97732402058 : Int) * 549755813888 = (48866201029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082F00AtanRatio) = q11EdgeS004G026082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082F00AtanH0 : Rat := ((8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G026082F00AtanH1 : Rat := ((2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G026082F00AtanH2 : Rat := ((1217557147444757292445006876841748846132014434790967319396229266580435812213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G026082F00AtanH3 : Rat := ((143805275178302202561889527176749155264556749230239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G026082F00AtanH4 : Rat := ((13212219414054441041286695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G026082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F00AtanP1 : Rat := ((9551622411831097831249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082F00AtanP2 : Rat := ((91233490698194118263073612647784791280900001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082F00AtanP3 : Rat := ((871427854462454933486503258798562564216015282339164526587941931249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082F00AtanP4 : Rat := ((8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082F00AtanP5 : Rat := ((79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082F00AtanP6 : Rat := ((759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082F00AtanH6_exact : hsum (-q11EdgeS004G026082F00AtanDown ^ 2) 6 0 = q11EdgeS004G026082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge8 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (-9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082F00AtanH5_exact : hsum (-q11EdgeS004G026082F00AtanDown ^ 2) 5 1 = q11EdgeS004G026082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge8 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (-9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9551622411831097831249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH6)) = q11EdgeS004G026082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F00AtanDown ^ 2) 5 0 q11EdgeS004G026082F00AtanH6 q11EdgeS004G026082F00AtanH5 q11EdgeS004G026082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e9e6716b7a0ae9f : q11EdgeS004G026082F00AtanH4 = N3.frac (13212219414054441041286695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanH4_exact : hsum (-q11EdgeS004G026082F00AtanDown ^ 2) 4 2 = q11EdgeS004G026082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge8 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (-9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F00AtanH4 = N3.frac (13212219414054441041286695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e9e6716b7a0ae9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9551622411831097831249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9551622411831097831249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH5) = N3.frac (-9551622411831097831249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9551622411831097831249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212219414054441041286695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH5)) = N3.frac (13212219414054441041286695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212219414054441041286695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212219414054441041286695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH5)) = q11EdgeS004G026082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F00AtanDown ^ 2) 4 1 q11EdgeS004G026082F00AtanH5 q11EdgeS004G026082F00AtanH4 q11EdgeS004G026082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2db31997d07b4db0 : q11EdgeS004G026082F00AtanH3 = N3.frac (143805275178302202561889527176749155264556749230239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanH3_exact : hsum (-q11EdgeS004G026082F00AtanDown ^ 2) 3 3 = q11EdgeS004G026082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge8 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (-9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F00AtanH3 = N3.frac (143805275178302202561889527176749155264556749230239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2db31997d07b4db0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F00AtanH4 = N3.frac (13212219414054441041286695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e9e6716b7a0ae9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9551622411831097831249 : Int) * (13212219414054441041286695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-126198131065312334325038751737551954482938932055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH4) = N3.frac (-126198131065312334325038751737551954482938932055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-126198131065312334325038751737551954482938932055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143805275178302202561889527176749155264556749230239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH4)) = N3.frac (143805275178302202561889527176749155264556749230239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143805275178302202561889527176749155264556749230239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143805275178302202561889527176749155264556749230239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH4)) = q11EdgeS004G026082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F00AtanDown ^ 2) 3 2 q11EdgeS004G026082F00AtanH4 q11EdgeS004G026082F00AtanH3 q11EdgeS004G026082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5c68b2ef493ca85 : q11EdgeS004G026082F00AtanH2 = N3.frac (1217557147444757292445006876841748846132014434790967319396229266580435812213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanH2_exact : hsum (-q11EdgeS004G026082F00AtanDown ^ 2) 2 4 = q11EdgeS004G026082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge8 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (-9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F00AtanH2 = N3.frac (1217557147444757292445006876841748846132014434790967319396229266580435812213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5c68b2ef493ca85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F00AtanH3 = N3.frac (143805275178302202561889527176749155264556749230239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2db31997d07b4db0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9551622411831097831249 : Int) * (143805275178302202561889527176749155264556749230239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1373573689332609591243658234618737067286381148767323716408766183069938511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH3) = N3.frac (-1373573689332609591243658234618737067286381148767323716408766183069938511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1373573689332609591243658234618737067286381148767323716408766183069938511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217557147444757292445006876841748846132014434790967319396229266580435812213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH3)) = N3.frac (1217557147444757292445006876841748846132014434790967319396229266580435812213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217557147444757292445006876841748846132014434790967319396229266580435812213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217557147444757292445006876841748846132014434790967319396229266580435812213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH3)) = q11EdgeS004G026082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F00AtanDown ^ 2) 2 3 q11EdgeS004G026082F00AtanH3 q11EdgeS004G026082F00AtanH2 q11EdgeS004G026082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_046545de935fe977 : q11EdgeS004G026082F00AtanH1 = N3.frac (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanH1_exact : hsum (-q11EdgeS004G026082F00AtanDown ^ 2) 1 5 = q11EdgeS004G026082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge8 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (-9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F00AtanH1 = N3.frac (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_046545de935fe977
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F00AtanH2 = N3.frac (1217557147444757292445006876841748846132014434790967319396229266580435812213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5c68b2ef493ca85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9551622411831097831249 : Int) * (1217557147444757292445006876841748846132014434790967319396229266580435812213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11629646137218484243636465377676987647090008048525566947415953923368825273644060383486476127244037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH2) = N3.frac (-11629646137218484243636465377676987647090008048525566947415953923368825273644060383486476127244037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11629646137218484243636465377676987647090008048525566947415953923368825273644060383486476127244037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH2)) = N3.frac (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH2)) = q11EdgeS004G026082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F00AtanDown ^ 2) 1 4 q11EdgeS004G026082F00AtanH2 q11EdgeS004G026082F00AtanH1 q11EdgeS004G026082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f96d9c4b2bba78e : q11EdgeS004G026082F00AtanH0 = N3.frac (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanH0_exact : hsum (-q11EdgeS004G026082F00AtanDown ^ 2) 0 6 = q11EdgeS004G026082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge8 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (-9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F00AtanH0 = N3.frac (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f96d9c4b2bba78e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F00AtanH1 = N3.frac (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_046545de935fe977
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9551622411831097831249 : Int) * (2455435380351432660922613605248155704719033715273408382341417103111294958002995774893034734284501243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23453391609767760279407939160524640604354384103719136652782176929220791891157831698478860020351783495216032841810944742507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH1) = N3.frac (-23453391609767760279407939160524640604354384103719136652782176929220791891157831698478860020351783495216032841810944742507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23453391609767760279407939160524640604354384103719136652782176929220791891157831698478860020351783495216032841810944742507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH1)) = N3.frac (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F00AtanDown ^ 2)) * q11EdgeS004G026082F00AtanH1)) = q11EdgeS004G026082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F00AtanDown ^ 2) 0 5 q11EdgeS004G026082F00AtanH1 q11EdgeS004G026082F00AtanH0 q11EdgeS004G026082F00AtanH1_exact hBridge33
theorem q11EdgeS004G026082F00AtanP0_exact : (q11EdgeS004G026082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a6c1175d3ae55e3 : q11EdgeS004G026082F00AtanP1 = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanP1_exact : (q11EdgeS004G026082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G026082F00AtanP1 = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a6c1175d3ae55e3
  have hBridge2 : q11EdgeS004G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge10 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9551622411831097831249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00AtanP0 * (q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9551622411831097831249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9551622411831097831249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F00AtanP0 * (q11EdgeS004G026082F00AtanDown ^ 2)) = q11EdgeS004G026082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00AtanDown ^ 2) 0 q11EdgeS004G026082F00AtanP0 q11EdgeS004G026082F00AtanP1 q11EdgeS004G026082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef6ed83a25bdbfa6 : q11EdgeS004G026082F00AtanP2 = N3.frac (91233490698194118263073612647784791280900001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanP2_exact : (q11EdgeS004G026082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G026082F00AtanP2 = N3.frac (91233490698194118263073612647784791280900001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef6ed83a25bdbfa6
  have hBridge2 : q11EdgeS004G026082F00AtanP1 = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a6c1175d3ae55e3
  have hBridge3 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge10 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9551622411831097831249 : Int) * (9551622411831097831249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (91233490698194118263073612647784791280900001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00AtanP1 * (q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (91233490698194118263073612647784791280900001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91233490698194118263073612647784791280900001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (91233490698194118263073612647784791280900001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F00AtanP1 * (q11EdgeS004G026082F00AtanDown ^ 2)) = q11EdgeS004G026082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00AtanDown ^ 2) 1 q11EdgeS004G026082F00AtanP1 q11EdgeS004G026082F00AtanP2 q11EdgeS004G026082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a18e67a519f252f : q11EdgeS004G026082F00AtanP3 = N3.frac (871427854462454933486503258798562564216015282339164526587941931249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanP3_exact : (q11EdgeS004G026082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G026082F00AtanP3 = N3.frac (871427854462454933486503258798562564216015282339164526587941931249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a18e67a519f252f
  have hBridge2 : q11EdgeS004G026082F00AtanP2 = N3.frac (91233490698194118263073612647784791280900001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef6ed83a25bdbfa6
  have hBridge3 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge10 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91233490698194118263073612647784791280900001 : Int) * (9551622411831097831249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (871427854462454933486503258798562564216015282339164526587941931249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00AtanP2 * (q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (871427854462454933486503258798562564216015282339164526587941931249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871427854462454933486503258798562564216015282339164526587941931249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (871427854462454933486503258798562564216015282339164526587941931249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F00AtanP2 * (q11EdgeS004G026082F00AtanDown ^ 2)) = q11EdgeS004G026082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00AtanDown ^ 2) 2 q11EdgeS004G026082F00AtanP2 q11EdgeS004G026082F00AtanP3 q11EdgeS004G026082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aed8ce92e72a2cb9 : q11EdgeS004G026082F00AtanP4 = N3.frac (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanP4_exact : (q11EdgeS004G026082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G026082F00AtanP4 = N3.frac (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aed8ce92e72a2cb9
  have hBridge2 : q11EdgeS004G026082F00AtanP3 = N3.frac (871427854462454933486503258798562564216015282339164526587941931249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a18e67a519f252f
  have hBridge3 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge10 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871427854462454933486503258798562564216015282339164526587941931249 : Int) * (9551622411831097831249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00AtanP3 * (q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F00AtanP3 * (q11EdgeS004G026082F00AtanDown ^ 2)) = q11EdgeS004G026082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00AtanDown ^ 2) 3 q11EdgeS004G026082F00AtanP3 q11EdgeS004G026082F00AtanP4 q11EdgeS004G026082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f159564c7b599a39 : q11EdgeS004G026082F00AtanP5 = N3.frac (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanP5_exact : (q11EdgeS004G026082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G026082F00AtanP5 = N3.frac (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f159564c7b599a39
  have hBridge2 : q11EdgeS004G026082F00AtanP4 = N3.frac (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aed8ce92e72a2cb9
  have hBridge3 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge10 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8323549824977472700700914394681916527551374540387826990278311562586401958274392561800001 : Int) * (9551622411831097831249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00AtanP4 * (q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F00AtanP4 * (q11EdgeS004G026082F00AtanDown ^ 2)) = q11EdgeS004G026082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00AtanDown ^ 2) 4 q11EdgeS004G026082F00AtanP4 q11EdgeS004G026082F00AtanP5 q11EdgeS004G026082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc4d899165b499fd : q11EdgeS004G026082F00AtanP6 = N3.frac (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanP6_exact : (q11EdgeS004G026082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G026082F00AtanP6 = N3.frac (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc4d899165b499fd
  have hBridge2 : q11EdgeS004G026082F00AtanP5 = N3.frac (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f159564c7b599a39
  have hBridge3 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97732402057 : Int) * (97732402057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9551622411831097831249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F00AtanDown ^ 2) = (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanDown) := pow_two q11EdgeS004G026082F00AtanDown
  have hBridge10 : (q11EdgeS004G026082F00AtanDown ^ 2) = N3.frac (9551622411831097831249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79503405054247640025987320432269925956602354459069989248878237019420837815095053877400606299987249034786031249 : Int) * (9551622411831097831249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F00AtanP5 * (q11EdgeS004G026082F00AtanDown ^ 2)) = N3.frac (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F00AtanP5 * (q11EdgeS004G026082F00AtanDown ^ 2)) = q11EdgeS004G026082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F00AtanDown ^ 2) 5 q11EdgeS004G026082F00AtanP5 q11EdgeS004G026082F00AtanP6 q11EdgeS004G026082F00AtanP5_exact hBridge19
def q11EdgeS004G026082F00AtanSeries : QI := ⟨((13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023 : Rat) / (45045 * 2 ^ 520)), ((13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G026082F00AtanShifted : QI := ⟨((4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G026082F00AtanPositive : QI := ⟨((18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G026082F00AtanValue : QI := ⟨((680137856991 : Rat) / 549755813888), ((21254308031 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_51881e5f7046af74 : q11EdgeS004G026082F00AtanSeries.lo = N3.frac (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a40a1c1019bfa2ab : q11EdgeS004G026082F00AtanSeries.hi = N3.frac (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanSeries_exact : atser q11EdgeS004G026082F00AtanRatio = q11EdgeS004G026082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082F00AtanRatio q11EdgeS004G026082F00AtanDown q11EdgeS004G026082F00AtanUp q11EdgeS004G026082F00AtanH0 q11EdgeS004G026082F00AtanP6 q11EdgeS004G026082F00AtanSeries
    q11EdgeS004G026082F00AtanDown_exact q11EdgeS004G026082F00AtanUp_exact q11EdgeS004G026082F00AtanH0_exact q11EdgeS004G026082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F00AtanDown = N3.frac (97732402057) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082F00AtanUp = N3.frac (48866201029) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082F00AtanH0 = N3.frac (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f96d9c4b2bba78e
  have hBridge7 : q11EdgeS004G026082F00AtanP6 = N3.frac (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc4d899165b499fd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97732402057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97732402057 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (97732402057 : Int) * (8924042435961370502878351991829911503948076188049540335305452493484123218397196907693242289095325802430188458043759119805333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (872168103325106337308047372627087690262582924862125614684111074997503503126523667304473071819779408122513326055813541996475236328769981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanH0) = N3.frac (872168103325106337308047372627087690262582924862125614684111074997503503126523667304473071819779408122513326055813541996475236328769981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97732402057 : Int) * (759386505533037536733577111063682140379626022923316720010734657927114366007973434912796144512240449124377463636859060468803842700001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (74216667275415079636518864710288325874431925083641488160039616944477103420511913808672713529549757731681911875987407142380412060623082166302057 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanP6) = N3.frac (74216667275415079636518864710288325874431925083641488160039616944477103420511913808672713529549757731681911875987407142380412060623082166302057) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74216667275415079636518864710288325874431925083641488160039616944477103420511913808672713529549757731681911875987407142380412060623082166302057 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (74216667275415079636518864710288325874431925083641488160039616944477103420511913808672713529549757731681911875987407142380412060623082166302057 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanP6) / (13 : Rat)) = N3.frac (74216667275415079636518864710288325874431925083641488160039616944477103420511913808672713529549757731681911875987407142380412060623082166302057) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((872168103325106337308047372627087690262582924862125614684111074997503503126523667304473071819779408122513326055813541996475236328769981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (74216667275415079636518864710288325874431925083641488160039616944477103420511913808672713529549757731681911875987407142380412060623082166302057 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanH0) - ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanP6) / (13 : Rat))) = N3.frac (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((872168103325106337308047372627087690262582924862125614684111074997503503126523667304473071819779408122513326055813541996475236328769981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (74216667275415079636518864710288325874431925083641488160039616944477103420511913808672713529549757731681911875987407142380412060623082166302057 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13707025009002787088123880114664713545419431307027394645841658286729390455743282404630202281411367271645445181181639211630603893690721681425727336500211369962033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanH0) + ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanP6) / (13 : Rat))) = N3.frac (13707025009002787088123880114664713545419431307027394645841658286729390455743282404630202281411367271645445181181639211630603893690721681425727336500211369962033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48866201029 : Int) * 1099511627776 - (97732402057 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G026082F00AtanUp - q11EdgeS004G026082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13707025009002787088123880114664713545419431307027394645841658286729390455743282404630202281411367271645445181181639211630603893690721681425727336500211369962033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanH0) + ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F00AtanUp - q11EdgeS004G026082F00AtanDown)) = N3.frac (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082F00AtanSeries.lo = N3.frac (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51881e5f7046af74
  have hBridge52 : q11EdgeS004G026082F00AtanSeries.hi = N3.frac (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a40a1c1019bfa2ab
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanH0) - ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanP6) / (13 : Rat))) = q11EdgeS004G026082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanH0) + ((q11EdgeS004G026082F00AtanDown * q11EdgeS004G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F00AtanUp - q11EdgeS004G026082F00AtanDown)) = q11EdgeS004G026082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_31a1235056505cf1 : q11EdgeS004G026082F00AtanShifted.lo = N3.frac (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac3ba291b5e3312f : q11EdgeS004G026082F00AtanShifted.hi = N3.frac (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanShifted_exact : atanS q11EdgeS004G026082F00AtanReduced = q11EdgeS004G026082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082F00AtanReduced q11EdgeS004G026082F00AtanRatio q11EdgeS004G026082F00AtanIndex q11EdgeS004G026082F00AtanSeries q11EdgeS004G026082F00AtanShifted
    q11EdgeS004G026082F00AtanIndex_exact q11EdgeS004G026082F00AtanRatio_exact q11EdgeS004G026082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082F00AtanSeries.lo = N3.frac (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51881e5f7046af74
  have hBridge9 : q11EdgeS004G026082F00AtanSeries.hi = N3.frac (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a40a1c1019bfa2ab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13707025009002272766619661488162832469686989008929084832600828651216441381197857178303498133848673169740685401360558655981303300959224985170147218540798896707023 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G026082F00AtanSeries.lo) = N3.frac (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13707025009143406251572863984727297592635464483269840249178001912219841180989607274605338623769686460057940177022533615742967655019047135490200877311833210939953 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G026082F00AtanSeries.hi) = N3.frac (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082F00AtanShifted.lo = N3.frac (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31a1235056505cf1
  have hBridge21 : q11EdgeS004G026082F00AtanShifted.hi = N3.frac (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac3ba291b5e3312f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G026082F00AtanSeries.lo) = q11EdgeS004G026082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G026082F00AtanSeries.hi) = q11EdgeS004G026082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0bbd9f82afc32b65 : q11EdgeS004G026082F00AtanPositive.lo = N3.frac (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30c187f67912b872 : q11EdgeS004G026082F00AtanPositive.hi = N3.frac (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F00AtanPositive_exact : atanP q11EdgeS004G026082F00AtanMagnitude = q11EdgeS004G026082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082F00AtanMagnitude q11EdgeS004G026082F00AtanReduced q11EdgeS004G026082F00AtanShifted q11EdgeS004G026082F00AtanPositive
    q11EdgeS004G026082F00AtanReduced_exact q11EdgeS004G026082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F00AtanMagnitude = N3.frac (14887166748253103666781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (14887166748253103666781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9727439657103103666780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082F00AtanShifted.lo = N3.frac (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31a1235056505cf1
  have hBridge24 : q11EdgeS004G026082F00AtanShifted.hi = N3.frac (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac3ba291b5e3312f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4919411216968321036491553702947940045807352843953127924117393397137964527209054202045687961172651135883667854786339536009901370739766153629361565623929828130738271599627848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F00AtanShifted.hi) = N3.frac (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4919411216954861498483586010843118989674098297231156719927227403056624215018242691690610858261926428548661572487720248500878022274185079337146617091779411713285707636274378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F00AtanShifted.lo) = N3.frac (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082F00AtanPositive.lo = N3.frac (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bbd9f82afc32b65
  have hBridge46 : q11EdgeS004G026082F00AtanPositive.hi = N3.frac (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30c187f67912b872
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F00AtanShifted.hi) = q11EdgeS004G026082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F00AtanShifted.lo) = q11EdgeS004G026082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082F00AtanValue_exact : atanI q11EdgeS004G026082F00AtanArgument = q11EdgeS004G026082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082F00AtanArgument q11EdgeS004G026082F00AtanMagnitude q11EdgeS004G026082F00AtanPositive q11EdgeS004G026082F00AtanValue
    q11EdgeS004G026082F00AtanMagnitude_exact q11EdgeS004G026082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F00AtanArgument = N3.frac (14887166748253103666781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (14887166748253103666781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14887166748253103666781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F00AtanPositive.lo = N3.frac (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bbd9f82afc32b65
  have hBridge10 : q11EdgeS004G026082F00AtanPositive.hi = N3.frac (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30c187f67912b872
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1360275713982 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6931801969645480829754854396713055432296482338443699350195803561316824850733382883126366452753505720130655018378744617735603898691104861617903874015577308872957197164899991552 rfl
  have hInt13 : (18241961761492175893481414924917458411122079969978798633770388929534652626975647450562917986527236215603008971211513558400327844719965941777742206354685116012746648132518164127 : Int) * 1099511627776 < ((1360275713982 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7813186023622690223719558592646864948863381757957285994031682406272209835171473649345323678128529555755514050273849722125415233419835891390814478510766883127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G026082F00AtanPositive.lo) = N3.frac (1360275713982) 1099511627776 := root129_rdn_cert (1360275713982 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1360275713984 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6985732601692236130149536879107592913450242997685200687547919893664384533056521046550735339013909923805459140209031405050483159642175791461848038115291482013317128443444330495 rfl
  have hInt17 : (18241961761505635431563107556988620322522706581647569439866354244097997865887596390755940262867485205600373704164543022288782038528809987769262250547390236195242803858503354721 : Int) * 1099511627776 ≤ (1360275713984 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7759255391575934923324876110252327467709621098715784656679566073924650152848335485920954791868125352080709928443562934810535972468764961546870314411052709986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G026082F00AtanPositive.hi) = N3.frac (1360275713984) 1099511627776 := root129_rup_cert (1360275713984 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082F00AtanValue.lo = N3.frac (680137856991) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G026082F00AtanValue.hi = N3.frac (21254308031) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1360275713982 : Int) * 549755813888 = (680137856991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082F00AtanPositive.lo) = q11EdgeS004G026082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1360275713984 : Int) * 17179869184 = (21254308031 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082F00AtanPositive.hi) = q11EdgeS004G026082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082F00 : EV := ⟨⟨((1065853390327 : Rat) / 1099511627776), ((266463347583 : Rat) / 274877906944)⟩, ⟨((1058726269285 : Rat) / 1099511627776), ((529363134643 : Rat) / 549755813888)⟩, ⟨((680137856991 : Rat) / 549755813888), ((21254308031 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS004G026082F00AtU_exact : edge q11EdgeS004G026082F00U q11EdgeS004G026082Y = q11EdgeS004G026082F00 := by
  refine q11Edge082_exact q11EdgeS004G026082F00U q11EdgeS004G026082Y q11EdgeS004G026082F00LogArgument q11EdgeS004G026082F00AtanArgument q11EdgeS004G026082F00LogValue q11EdgeS004G026082F00AtanValue q11EdgeS004G026082F00
    q11EdgeS004G026082F00LogArgument_exact q11EdgeS004G026082F00AtanArgument_exact q11EdgeS004G026082F00LogValue_exact q11EdgeS004G026082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F00U = N3.frac (14887166748253103666781) (6015342333485144845000) := rfl
  have hBridge5 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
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
  have hInt17 : 0 < (6015342333485144845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6015342333485144844999 rfl
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (14887166748253103666781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14887166748253103666781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082F00LogValue.lo = N3.frac (1058726269285) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G026082F00LogValue.hi = N3.frac (529363134643) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1058726269285 : Int) * (1099511627776 : Int) = (1058726269285 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.lo) = N3.frac (1058726269285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (529363134643 : Int) * (549755813888 : Int) = (529363134643 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.hi) = N3.frac (529363134643) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082F00AtanValue.lo = N3.frac (680137856991) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G026082F00AtanValue.hi = N3.frac (21254308031) (17179869184) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1058726269285 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-40785358491 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.lo) - (1 : Rat)) = N3.frac (-40785358491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14887166748253103666781 : Int) * (-40785358491 : Int) * (6613938840720133839641085214720000 : Int) = (-607178432742797581053049692987471 : Int) * 6015342333485144845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.lo) - (1 : Rat))) = N3.frac (-607178432742797581053049692987471) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (680137856991 : Int) * (5167139719312604562219597824 : Int) = (5483321447551823627702578125 : Int) * 1203068466697028969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.lo) = N3.frac (5483321447551823627702578125) (5167139719312604562219597824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-607178432742797581053049692987471 : Int) * 5167139719312604562219597824 + (5483321447551823627702578125 : Int) * 6613938840720133839641085214720000) * (6613938840720133839641085214720000 : Int) = (6411473020123536662406250307012529 : Int) * 6613938840720133839641085214720000 * 5167139719312604562219597824 := rfl
  have hBridge57 : ((q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.lo)) = N3.frac (6411473020123536662406250307012529) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((529363134643 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-20392679245 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.hi) - (1 : Rat)) = N3.frac (-20392679245) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (661393884072013383964108521472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14887166748253103666781 : Int) * (-20392679245 : Int) * (661393884072013383964108521472000 : Int) = (-60717843272791041430479658932069 : Int) * 6015342333485144845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.hi) - (1 : Rat))) = N3.frac (-60717843272791041430479658932069) (661393884072013383964108521472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (161473116228518892569362432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (21254308031 : Int) * (161473116228518892569362432 : Int) = (171353795236246428165078125 : Int) * 1203068466697028969 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.hi) = N3.frac (171353795236246428165078125) (161473116228518892569362432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (661393884072013383964108521472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (161473116228518892569362432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (661393884072013383964108521472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-60717843272791041430479658932069 : Int) * 161473116228518892569362432 + (171353795236246428165078125 : Int) * 661393884072013383964108521472000) * (661393884072013383964108521472000 : Int) = (641147302014874328333680341067931 : Int) * 661393884072013383964108521472000 * 161473116228518892569362432 := rfl
  have hBridge77 : ((q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.hi)) = N3.frac (641147302014874328333680341067931) (661393884072013383964108521472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6613938840720133839641085214720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1065853390327 : Int) * 6613938840720133839641085214720000 ≤ (6411473020123536662406250307012529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953905141659635109020742402965504 rfl
  have hInt80 : (6411473020123536662406250307012529 : Int) * 1099511627776 < ((1065853390327 : Int)+1) * 6613938840720133839641085214720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5660033699060498730620342811754495 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.lo))) = N3.frac (1065853390327) 1099511627776 := root129_rdn_cert (1065853390327 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (661393884072013383964108521472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1065853390332 : Int)-1) * 661393884072013383964108521472000 < (641147302014874328333680341067931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221312258886413461512765315219455 rfl
  have hInt84 : (641147302014874328333680341067931 : Int) * 1099511627776 ≤ (1065853390332 : Int) * 661393884072013383964108521472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440081625185599922451343206252544 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.hi))) = N3.frac (1065853390332) 1099511627776 := root129_rup_cert (1065853390332 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082F00.g.lo = N3.frac (1065853390327) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1065853390327 : Int) * 1099511627776 = (1065853390327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.lo))) = q11EdgeS004G026082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082F00.g.hi = N3.frac (266463347583) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1065853390332 : Int) * 274877906944 = (266463347583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F00AtanValue.hi))) = q11EdgeS004G026082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082F00.l.lo = N3.frac (1058726269285) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1058726269285 : Int) * 1099511627776 = (1058726269285 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.lo) = q11EdgeS004G026082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082F00.l.hi = N3.frac (529363134643) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (529363134643 : Int) * 549755813888 = (529363134643 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F00LogValue.hi) = q11EdgeS004G026082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082F00.a.lo = N3.frac (680137856991) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (680137856991 : Int) * 549755813888 = (680137856991 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G026082F00AtanValue.lo = q11EdgeS004G026082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082F00.a.hi = N3.frac (21254308031) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (21254308031 : Int) * 17179869184 = (21254308031 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS004G026082F00AtanValue.hi = q11EdgeS004G026082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082F00_exact : edge (q11EdgeS004G026082X + frequencyEdge 0) q11EdgeS004G026082Y = q11EdgeS004G026082F00 := by
  rw [q11EdgeS004G026082F00U_exact]
  exact q11EdgeS004G026082F00AtU_exact

end Li2Lean.P0.Q11Data
end
