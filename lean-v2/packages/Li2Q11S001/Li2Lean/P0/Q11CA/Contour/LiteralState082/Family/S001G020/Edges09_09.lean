/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082F00U : Rat := ((14535771413461597335741 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082F00LogArgument : Rat := ((211571350260421694163497554044429189476019081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082F00AtanArgument : Rat := ((4845257137820532445247 : Rat) / 177231698950000000000)
theorem q11EdgeS001G020082F00U_exact : q11EdgeS001G020082X + frequencyEdge 0 = q11EdgeS001G020082F00U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 2 + (1 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (14535771413461597335741 : Int) * 5010781627963400045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G020082X + frequencyEdge 0) = N3.frac (14535771413461597335741) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082F00U = N3.frac (14535771413461597335741) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14535771413461597335741 : Int) * 5010781627963400045000 = (14535771413461597335741 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X + frequencyEdge 0) = q11EdgeS001G020082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082F00LogArgument_exact : q11EdgeS001G020082F00U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082F00LogArgument := by
  have hBridge1 : q11EdgeS001G020082F00U = N3.frac (14535771413461597335741) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14535771413461597335741 : Int) * (14535771413461597335741 : Int) * (25107932523135541619802086076706002025000000 : Int) = (211288650584407363283575054044429189476019081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082F00U * q11EdgeS001G020082F00U) = N3.frac (211288650584407363283575054044429189476019081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00U ^ 2) = (q11EdgeS001G020082F00U * q11EdgeS001G020082F00U) := pow_two q11EdgeS001G020082F00U
  have hBridge8 : (q11EdgeS001G020082F00U ^ 2) = N3.frac (211288650584407363283575054044429189476019081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211288650584407363283575054044429189476019081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (211571350260421694163497554044429189476019081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082F00U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (211571350260421694163497554044429189476019081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082F00LogArgument = N3.frac (211571350260421694163497554044429189476019081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211571350260421694163497554044429189476019081 : Int) * 25107932523135541619802086076706002025000000 = (211571350260421694163497554044429189476019081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082F00U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082F00AtanArgument_exact : q11EdgeS001G020082F00U / q11EdgeS001G020082Y = q11EdgeS001G020082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G020082F00U = N3.frac (14535771413461597335741) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14535771413461597335741 : Int) * 1002156325592680009 * (177231698950000000000 : Int) = (4845257137820532445247 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082F00U / q11EdgeS001G020082Y) = N3.frac (4845257137820532445247) (177231698950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082F00AtanArgument = N3.frac (4845257137820532445247) (177231698950000000000) := rfl
  have hInt10 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4845257137820532445247 : Int) * 177231698950000000000 = (4845257137820532445247 : Int) * 177231698950000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082F00U / q11EdgeS001G020082Y) = q11EdgeS001G020082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082F00LogK : Int := 3
def q11EdgeS001G020082F00LogDown : Rat := ((1158125820899 : Rat) / 1099511627776)
def q11EdgeS001G020082F00LogUp : Rat := ((289531455225 : Rat) / 274877906944)
def q11EdgeS001G020082F00LogY : Rat := ((58614193123 : Rat) / 2257637448675)
theorem q11EdgeS001G020082F00LogK_exact : logRed q11EdgeS001G020082F00LogArgument = q11EdgeS001G020082F00LogK := by
  have hBridge1 : q11EdgeS001G020082F00LogArgument = N3.frac (211571350260421694163497554044429189476019081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10361848226990642955879512620600021957124679 : Int) * 211571350260421694163497554044429189476019081 + (87313848663481696780181879972595911801620564 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082F00LogArgument.num = (211571350260421694163497554044429189476019081 : Int) ∧ q11EdgeS001G020082F00LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-10361848226990642955879512620600021957124679) (87313848663481696780181879972595911801620564) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211571350260421694163497554044429189476019081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211571350260421694163497554044429189476019081 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211571350260421694163497554044429189476019081 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200863460185084332958416688613648016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211571350260421694163497554044429189476019081 : Int) * 1 * (200863460185084332958416688613648016200000000 : Int) = (211571350260421694163497554044429189476019081 : Int) * 25107932523135541619802086076706002025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082F00LogArgument / pow2z (3 : Int)) = N3.frac (211571350260421694163497554044429189476019081) (200863460185084332958416688613648016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200863460185084332958416688613648016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200863460185084332958416688613648016199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211571350260421694163497554044429189476019081 : Int) * 3 ≤ (4 : Int) * 200863460185084332958416688613648016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168739789959072249343174092321304496371942757 rfl
  have hBridge42 : (q11EdgeS001G020082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200863460185084332958416688613648016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200863460185084332958416688613648016199999999 rfl
  have hInt45 : (2 : Int) * 200863460185084332958416688613648016200000000 ≤ (211571350260421694163497554044429189476019081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232987130411096416573659284905991536028057243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G020082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211571350260421694163497554044429189476019081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G020082F00LogDown_exact : rdn (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK) = q11EdgeS001G020082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogArgument = N3.frac (211571350260421694163497554044429189476019081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200863460185084332958416688613648016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211571350260421694163497554044429189476019081 : Int) * 1 * (200863460185084332958416688613648016200000000 : Int) = (211571350260421694163497554044429189476019081 : Int) * 25107932523135541619802086076706002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK) = N3.frac (211571350260421694163497554044429189476019081) (200863460185084332958416688613648016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200863460185084332958416688613648016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158125820899 : Int) * 200863460185084332958416688613648016200000000 ≤ (211571350260421694163497554044429189476019081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138102874880665596802495328878217702945593856 rfl
  have hInt18 : (211571350260421694163497554044429189476019081 : Int) * 1099511627776 < ((1158125820899 : Int)+1) * 200863460185084332958416688613648016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62760585304418736155921359735430313254406143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK)) = N3.frac (1158125820899) 1099511627776 := root129_rdn_cert (1158125820899 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F00LogDown = N3.frac (1158125820899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158125820899 : Int) * 1099511627776 = (1158125820899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK)) = q11EdgeS001G020082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F00LogUp_exact : rup (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK) = q11EdgeS001G020082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogArgument = N3.frac (211571350260421694163497554044429189476019081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200863460185084332958416688613648016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211571350260421694163497554044429189476019081 : Int) * 1 * (200863460185084332958416688613648016200000000 : Int) = (211571350260421694163497554044429189476019081 : Int) * 25107932523135541619802086076706002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK) = N3.frac (211571350260421694163497554044429189476019081) (200863460185084332958416688613648016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200863460185084332958416688613648016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158125820900 : Int)-1) * 200863460185084332958416688613648016200000000 < (211571350260421694163497554044429189476019081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138102874880665596802495328878217702945593855 rfl
  have hInt18 : (211571350260421694163497554044429189476019081 : Int) * 1099511627776 ≤ (1158125820900 : Int) * 200863460185084332958416688613648016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62760585304418736155921359735430313254406144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK)) = N3.frac (1158125820900) 1099511627776 := root129_rup_cert (1158125820900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F00LogUp = N3.frac (289531455225) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158125820900 : Int) * 274877906944 = (289531455225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082F00LogArgument / pow2z q11EdgeS001G020082F00LogK)) = q11EdgeS001G020082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F00LogY_exact : logCoordinate q11EdgeS001G020082F00LogDown = q11EdgeS001G020082F00LogY := by
  have hBridge1 : q11EdgeS001G020082F00LogDown = N3.frac (1158125820899) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158125820899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (58614193123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082F00LogDown - (1 : Rat)) = N3.frac (58614193123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158125820899 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2257637448675 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082F00LogDown + (1 : Rat)) = N3.frac (2257637448675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58614193123 : Int) * 1099511627776 * (2257637448675 : Int) = (58614193123 : Int) * 1099511627776 * (2257637448675 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082F00LogDown - (1 : Rat)) / (q11EdgeS001G020082F00LogDown + (1 : Rat))) = N3.frac (58614193123) (2257637448675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082F00LogDown = ((q11EdgeS001G020082F00LogDown - (1 : Rat)) / (q11EdgeS001G020082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082F00LogDown = N3.frac (58614193123) (2257637448675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt23 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58614193123 : Int) * 2257637448675 = (58614193123 : Int) * 2257637448675 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082F00LogDown = q11EdgeS001G020082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082F00LogH0 : Rat := ((12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508 : Rat) / 12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625)
def q11EdgeS001G020082F00LogH1 : Rat := ((825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627 : Rat) / 2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625)
def q11EdgeS001G020082F00LogH2 : Rat := ((97148430182397673394774083570064396541088676644189891296474278569786926688 : Rat) / 485508270672329033523095573304543586322667123479111035950334802117431640625)
def q11EdgeS001G020082F00LogH3 : Rat := ((13615009353490825555817028555788576683075694433547 : Rat) / 95255098806202862785876835036654468506506678515625)
def q11EdgeS001G020082F00LogH4 : Rat := ((2077670961443575515416668 : Rat) / 18688731782085798617270625)
def q11EdgeS001G020082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F00LogP1 : Rat := ((3435623635460340493129 : Rat) / 5096926849659763259255625)
def q11EdgeS001G020082F00LogP2 : Rat := ((11803509764533726581895008377444250896210641 : Rat) / 25978663310782598941602773191814855047229094140625)
def q11EdgeS001G020082F00LogP3 : Rat := ((40552417128418989305044676239532073033667482776367641675397185689 : Rat) / 132411346546998827324480610901239159906181942767030282531909491486572265625)
def q11EdgeS001G020082F00LogP4 : Rat := ((139322842761443029537693018076271354722496498381974221229890763361863271722013041630881 : Rat) / 674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625)
def q11EdgeS001G020082F00LogP5 : Rat := ((478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649 : Rat) / 3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625)
def q11EdgeS001G020082F00LogP6 : Rat := ((1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721 : Rat) / 17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625)
theorem q11EdgeS001G020082F00LogH6_exact : hsum (q11EdgeS001G020082F00LogY ^ 2) 6 0 = q11EdgeS001G020082F00LogH6 := by
  have hBridge1 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt2 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge6 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge8 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082F00LogH5_exact : hsum (q11EdgeS001G020082F00LogY ^ 2) 5 1 = q11EdgeS001G020082F00LogH5 := by
  have hBridge1 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt2 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge6 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge8 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3435623635460340493129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5096926849659763259255625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH6)) = q11EdgeS001G020082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 5 0 q11EdgeS001G020082F00LogH6 q11EdgeS001G020082F00LogH5 q11EdgeS001G020082F00LogH6_exact hBridge32
theorem q11EdgeS001G020082F00LogH4_exact : hsum (q11EdgeS001G020082F00LogY ^ 2) 4 2 = q11EdgeS001G020082F00LogH4 := by
  have hBridge1 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt2 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge6 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge8 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogH4 = N3.frac (2077670961443575515416668) (18688731782085798617270625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56066195346257395851811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3435623635460340493129 : Int) * (1 : Int) * (56066195346257395851811875 : Int) = (3435623635460340493129 : Int) * 5096926849659763259255625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH5) = N3.frac (3435623635460340493129) (56066195346257395851811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56066195346257395851811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18688731782085798617270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56066195346257395851811875 + (3435623635460340493129 : Int) * 9) * (18688731782085798617270625 : Int) = (2077670961443575515416668 : Int) * 9 * 56066195346257395851811875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH5)) = N3.frac (2077670961443575515416668) (18688731782085798617270625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18688731782085798617270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18688731782085798617270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2077670961443575515416668 : Int) * 18688731782085798617270625 = (2077670961443575515416668 : Int) * 18688731782085798617270625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH5)) = q11EdgeS001G020082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 4 1 q11EdgeS001G020082F00LogH5 q11EdgeS001G020082F00LogH4 q11EdgeS001G020082F00LogH5_exact hBridge32
theorem q11EdgeS001G020082F00LogH3_exact : hsum (q11EdgeS001G020082F00LogY ^ 2) 3 3 = q11EdgeS001G020082F00LogH3 := by
  have hBridge1 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt2 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge6 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge8 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogH3 = N3.frac (13615009353490825555817028555788576683075694433547) (95255098806202862785876835036654468506506678515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F00LogH4 = N3.frac (2077670961443575515416668) (18688731782085798617270625) := rfl
  have hInt19 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18688731782085798617270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95255098806202862785876835036654468506506678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3435623635460340493129 : Int) * (2077670961443575515416668 : Int) * (95255098806202862785876835036654468506506678515625 : Int) = (7138095461845157834623550552224039289026074172 : Int) * 5096926849659763259255625 * 18688731782085798617270625 := rfl
  have hBridge23 : ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH4) = N3.frac (7138095461845157834623550552224039289026074172) (95255098806202862785876835036654468506506678515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95255098806202862785876835036654468506506678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95255098806202862785876835036654468506506678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95255098806202862785876835036654468506506678515625 + (7138095461845157834623550552224039289026074172 : Int) * 7) * (95255098806202862785876835036654468506506678515625 : Int) = (13615009353490825555817028555788576683075694433547 : Int) * 7 * 95255098806202862785876835036654468506506678515625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH4)) = N3.frac (13615009353490825555817028555788576683075694433547) (95255098806202862785876835036654468506506678515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95255098806202862785876835036654468506506678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95255098806202862785876835036654468506506678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13615009353490825555817028555788576683075694433547 : Int) * 95255098806202862785876835036654468506506678515625 = (13615009353490825555817028555788576683075694433547 : Int) * 95255098806202862785876835036654468506506678515625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH4)) = q11EdgeS001G020082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 3 2 q11EdgeS001G020082F00LogH4 q11EdgeS001G020082F00LogH3 q11EdgeS001G020082F00LogH4_exact hBridge32
theorem q11EdgeS001G020082F00LogH2_exact : hsum (q11EdgeS001G020082F00LogY ^ 2) 2 4 = q11EdgeS001G020082F00LogH2 := by
  have hBridge1 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt2 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge6 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge8 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogH2 = N3.frac (97148430182397673394774083570064396541088676644189891296474278569786926688) (485508270672329033523095573304543586322667123479111035950334802117431640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F00LogH3 = N3.frac (13615009353490825555817028555788576683075694433547) (95255098806202862785876835036654468506506678515625) := rfl
  have hInt19 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95255098806202862785876835036654468506506678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3435623635460340493129 : Int) * (13615009353490825555817028555788576683075694433547 : Int) * (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) = (46776047931866690154968909155679276555251948367684106407318146300598563 : Int) * 5096926849659763259255625 * 95255098806202862785876835036654468506506678515625 := rfl
  have hBridge23 : ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH3) = N3.frac (46776047931866690154968909155679276555251948367684106407318146300598563) (485508270672329033523095573304543586322667123479111035950334802117431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 485508270672329033523095573304543586322667123479111035950334802117431640625 + (46776047931866690154968909155679276555251948367684106407318146300598563 : Int) * 5) * (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) = (97148430182397673394774083570064396541088676644189891296474278569786926688 : Int) * 5 * 485508270672329033523095573304543586322667123479111035950334802117431640625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH3)) = N3.frac (97148430182397673394774083570064396541088676644189891296474278569786926688) (485508270672329033523095573304543586322667123479111035950334802117431640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97148430182397673394774083570064396541088676644189891296474278569786926688 : Int) * 485508270672329033523095573304543586322667123479111035950334802117431640625 = (97148430182397673394774083570064396541088676644189891296474278569786926688 : Int) * 485508270672329033523095573304543586322667123479111035950334802117431640625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH3)) = q11EdgeS001G020082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 2 3 q11EdgeS001G020082F00LogH3 q11EdgeS001G020082F00LogH2 q11EdgeS001G020082F00LogH3_exact hBridge32
theorem q11EdgeS001G020082F00LogH1_exact : hsum (q11EdgeS001G020082F00LogY ^ 2) 1 5 = q11EdgeS001G020082F00LogH1 := by
  have hBridge1 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt2 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge6 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge8 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogH1 = N3.frac (825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627) (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F00LogH2 = N3.frac (97148430182397673394774083570064396541088676644189891296474278569786926688) (485508270672329033523095573304543586322667123479111035950334802117431640625) := rfl
  have hInt19 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485508270672329033523095573304543586322667123479111035950334802117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3435623635460340493129 : Int) * (97148430182397673394774083570064396541088676644189891296474278569786926688 : Int) * (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) = (333765442882514163940969699384911004350769007235661839283152223056069836779185301552011290726752 : Int) * 5096926849659763259255625 * 485508270672329033523095573304543586322667123479111035950334802117431640625 := rfl
  have hBridge23 : ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH2) = N3.frac (333765442882514163940969699384911004350769007235661839283152223056069836779185301552011290726752) (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 + (333765442882514163940969699384911004350769007235661839283152223056069836779185301552011290726752 : Int) * 3) * (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) = (825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627 : Int) * 3 * 2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH2)) = N3.frac (825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627) (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627 : Int) * 2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 = (825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627 : Int) * 2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH2)) = q11EdgeS001G020082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 1 4 q11EdgeS001G020082F00LogH2 q11EdgeS001G020082F00LogH1 q11EdgeS001G020082F00LogH2_exact hBridge32
theorem q11EdgeS001G020082F00LogH0_exact : hsum (q11EdgeS001G020082F00LogY ^ 2) 0 6 = q11EdgeS001G020082F00LogH0 := by
  have hBridge1 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt2 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge6 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge8 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F00LogH0 = N3.frac (12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508) (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F00LogH1 = N3.frac (825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627) (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625) := rfl
  have hInt19 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3435623635460340493129 : Int) * (825200478950107064624082591411754162746007975972583652172593546353804799761646776749797097960648627 : Int) * (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) = (2835078269474181012413149811562667469479532635715336339854167828926935367584949454150854970078129690777397254189876783883 : Int) * 5096926849659763259255625 * 2474600140521673651380424865137107755224971620896043970999931182392246189774602774344735260009765625 := rfl
  have hBridge23 : ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH1) = N3.frac (2835078269474181012413149811562667469479532635715336339854167828926935367584949454150854970078129690777397254189876783883) (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 + (2835078269474181012413149811562667469479532635715336339854167828926935367584949454150854970078129690777397254189876783883 : Int) * 1) * (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) = (12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508 : Int) * 1 * 12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH1)) = N3.frac (12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508) (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508 : Int) * 12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 = (12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508 : Int) * 12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F00LogY ^ 2) * q11EdgeS001G020082F00LogH1)) = q11EdgeS001G020082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 0 5 q11EdgeS001G020082F00LogH1 q11EdgeS001G020082F00LogH0 q11EdgeS001G020082F00LogH1_exact hBridge32
theorem q11EdgeS001G020082F00LogP0_exact : (q11EdgeS001G020082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F00LogP0 := by
  have hBridge1 : q11EdgeS001G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082F00LogP1_exact : (q11EdgeS001G020082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F00LogP1 := by
  have hBridge1 : q11EdgeS001G020082F00LogP1 = N3.frac (3435623635460340493129) (5096926849659763259255625) := rfl
  have hBridge2 : q11EdgeS001G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt4 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge8 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge10 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3435623635460340493129 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 1 * 5096926849659763259255625 := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogP0 * (q11EdgeS001G020082F00LogY ^ 2)) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3435623635460340493129 : Int) * 5096926849659763259255625 = (3435623635460340493129 : Int) * 5096926849659763259255625 := rfl
  have hBridge19 : (q11EdgeS001G020082F00LogP0 * (q11EdgeS001G020082F00LogY ^ 2)) = q11EdgeS001G020082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 0 q11EdgeS001G020082F00LogP0 q11EdgeS001G020082F00LogP1 q11EdgeS001G020082F00LogP0_exact hBridge19
theorem q11EdgeS001G020082F00LogP2_exact : (q11EdgeS001G020082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F00LogP2 := by
  have hBridge1 : q11EdgeS001G020082F00LogP2 = N3.frac (11803509764533726581895008377444250896210641) (25978663310782598941602773191814855047229094140625) := rfl
  have hBridge2 : q11EdgeS001G020082F00LogP1 = N3.frac (3435623635460340493129) (5096926849659763259255625) := rfl
  have hBridge3 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt4 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge8 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge10 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge9.trans hBridge8
  have hInt11 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25978663310782598941602773191814855047229094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3435623635460340493129 : Int) * (3435623635460340493129 : Int) * (25978663310782598941602773191814855047229094140625 : Int) = (11803509764533726581895008377444250896210641 : Int) * 5096926849659763259255625 * 5096926849659763259255625 := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogP1 * (q11EdgeS001G020082F00LogY ^ 2)) = N3.frac (11803509764533726581895008377444250896210641) (25978663310782598941602773191814855047229094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25978663310782598941602773191814855047229094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25978663310782598941602773191814855047229094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11803509764533726581895008377444250896210641 : Int) * 25978663310782598941602773191814855047229094140625 = (11803509764533726581895008377444250896210641 : Int) * 25978663310782598941602773191814855047229094140625 := rfl
  have hBridge19 : (q11EdgeS001G020082F00LogP1 * (q11EdgeS001G020082F00LogY ^ 2)) = q11EdgeS001G020082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 1 q11EdgeS001G020082F00LogP1 q11EdgeS001G020082F00LogP2 q11EdgeS001G020082F00LogP1_exact hBridge19
theorem q11EdgeS001G020082F00LogP3_exact : (q11EdgeS001G020082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F00LogP3 := by
  have hBridge1 : q11EdgeS001G020082F00LogP3 = N3.frac (40552417128418989305044676239532073033667482776367641675397185689) (132411346546998827324480610901239159906181942767030282531909491486572265625) := rfl
  have hBridge2 : q11EdgeS001G020082F00LogP2 = N3.frac (11803509764533726581895008377444250896210641) (25978663310782598941602773191814855047229094140625) := rfl
  have hBridge3 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt4 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge8 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge10 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge9.trans hBridge8
  have hInt11 : (25978663310782598941602773191814855047229094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132411346546998827324480610901239159906181942767030282531909491486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11803509764533726581895008377444250896210641 : Int) * (3435623635460340493129 : Int) * (132411346546998827324480610901239159906181942767030282531909491486572265625 : Int) = (40552417128418989305044676239532073033667482776367641675397185689 : Int) * 25978663310782598941602773191814855047229094140625 * 5096926849659763259255625 := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogP2 * (q11EdgeS001G020082F00LogY ^ 2)) = N3.frac (40552417128418989305044676239532073033667482776367641675397185689) (132411346546998827324480610901239159906181942767030282531909491486572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132411346546998827324480610901239159906181942767030282531909491486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132411346546998827324480610901239159906181942767030282531909491486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40552417128418989305044676239532073033667482776367641675397185689 : Int) * 132411346546998827324480610901239159906181942767030282531909491486572265625 = (40552417128418989305044676239532073033667482776367641675397185689 : Int) * 132411346546998827324480610901239159906181942767030282531909491486572265625 := rfl
  have hBridge19 : (q11EdgeS001G020082F00LogP2 * (q11EdgeS001G020082F00LogY ^ 2)) = q11EdgeS001G020082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 2 q11EdgeS001G020082F00LogP2 q11EdgeS001G020082F00LogP3 q11EdgeS001G020082F00LogP2_exact hBridge19
theorem q11EdgeS001G020082F00LogP4_exact : (q11EdgeS001G020082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F00LogP4 := by
  have hBridge1 : q11EdgeS001G020082F00LogP4 = N3.frac (139322842761443029537693018076271354722496498381974221229890763361863271722013041630881) (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625) := rfl
  have hBridge2 : q11EdgeS001G020082F00LogP3 = N3.frac (40552417128418989305044676239532073033667482776367641675397185689) (132411346546998827324480610901239159906181942767030282531909491486572265625) := rfl
  have hBridge3 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt4 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge8 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge10 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge9.trans hBridge8
  have hInt11 : (132411346546998827324480610901239159906181942767030282531909491486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40552417128418989305044676239532073033667482776367641675397185689 : Int) * (3435623635460340493129 : Int) * (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 : Int) = (139322842761443029537693018076271354722496498381974221229890763361863271722013041630881 : Int) * 132411346546998827324480610901239159906181942767030282531909491486572265625 * 5096926849659763259255625 := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogP3 * (q11EdgeS001G020082F00LogY ^ 2)) = N3.frac (139322842761443029537693018076271354722496498381974221229890763361863271722013041630881) (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139322842761443029537693018076271354722496498381974221229890763361863271722013041630881 : Int) * 674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 = (139322842761443029537693018076271354722496498381974221229890763361863271722013041630881 : Int) * 674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 := rfl
  have hBridge19 : (q11EdgeS001G020082F00LogP3 * (q11EdgeS001G020082F00LogY ^ 2)) = q11EdgeS001G020082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 3 q11EdgeS001G020082F00LogP3 q11EdgeS001G020082F00LogP4 q11EdgeS001G020082F00LogP3_exact hBridge19
theorem q11EdgeS001G020082F00LogP5_exact : (q11EdgeS001G020082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F00LogP5 := by
  have hBridge1 : q11EdgeS001G020082F00LogP5 = N3.frac (478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649) (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625) := rfl
  have hBridge2 : q11EdgeS001G020082F00LogP4 = N3.frac (139322842761443029537693018076271354722496498381974221229890763361863271722013041630881) (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625) := rfl
  have hBridge3 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt4 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge8 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge10 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge9.trans hBridge8
  have hInt11 : (674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139322842761443029537693018076271354722496498381974221229890763361863271722013041630881 : Int) * (3435623635460340493129 : Int) * (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 : Int) = (478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649 : Int) * 674890947415001904921934054128302115061355896608011992090890322470612597211255302094018707275390625 * 5096926849659763259255625 := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogP4 * (q11EdgeS001G020082F00LogY ^ 2)) = N3.frac (478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649) (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649 : Int) * 3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 = (478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649 : Int) * 3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 := rfl
  have hBridge19 : (q11EdgeS001G020082F00LogP4 * (q11EdgeS001G020082F00LogY ^ 2)) = q11EdgeS001G020082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 4 q11EdgeS001G020082F00LogP4 q11EdgeS001G020082F00LogP5 q11EdgeS001G020082F00LogP4_exact hBridge19
theorem q11EdgeS001G020082F00LogP6_exact : (q11EdgeS001G020082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F00LogP6 := by
  have hBridge1 : q11EdgeS001G020082F00LogP6 = N3.frac (1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721) (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625) := rfl
  have hBridge2 : q11EdgeS001G020082F00LogP5 = N3.frac (478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649) (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625) := rfl
  have hBridge3 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hInt4 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge8 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge10 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge9.trans hBridge8
  have hInt11 : (3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478660851550738285126638068602341415792328902412420813433265238679743168847377539982078514061363965934716649 : Int) * (3435623635460340493129 : Int) * (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 : Int) = (1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721 : Int) * 3439869790471838605691389210209425555120152551921864730469562671398124449046675811780712326172916556842152886295318603515625 * 5096926849659763259255625 := rfl
  have hBridge15 : (q11EdgeS001G020082F00LogP5 * (q11EdgeS001G020082F00LogY ^ 2)) = N3.frac (1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721) (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721 : Int) * 17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 = (1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721 : Int) * 17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 := rfl
  have hBridge19 : (q11EdgeS001G020082F00LogP5 * (q11EdgeS001G020082F00LogY ^ 2)) = q11EdgeS001G020082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00LogY ^ 2) 5 q11EdgeS001G020082F00LogP5 q11EdgeS001G020082F00LogP6 q11EdgeS001G020082F00LogP5_exact hBridge19
def q11EdgeS001G020082F00LogPositive : QI := ⟨((2343475402253 : Rat) / 1099511627776), ((2343475402255 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F00LogPositive_exact : logPos q11EdgeS001G020082F00LogArgument q11EdgeS001G020082F00LogK = q11EdgeS001G020082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082F00LogArgument q11EdgeS001G020082F00LogK q11EdgeS001G020082F00LogDown q11EdgeS001G020082F00LogUp q11EdgeS001G020082F00LogY q11EdgeS001G020082F00LogH0 q11EdgeS001G020082F00LogP6 q11EdgeS001G020082F00LogPositive
    q11EdgeS001G020082F00LogDown_exact q11EdgeS001G020082F00LogUp_exact q11EdgeS001G020082F00LogY_exact q11EdgeS001G020082F00LogH0_exact q11EdgeS001G020082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F00LogDown = N3.frac (1158125820899) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F00LogUp = N3.frac (289531455225) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G020082F00LogY = N3.frac (58614193123) (2257637448675) := rfl
  have hBridge7 : q11EdgeS001G020082F00LogH0 = N3.frac (12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508) (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625) := rfl
  have hBridge8 : q11EdgeS001G020082F00LogP6 = N3.frac (1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721) (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158125820899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158125820898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2257637448675 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2257637448674 rfl
  have hInt15 : (0 : Int) * 2257637448675 ≤ (58614193123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58614193123 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G020082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58614193123 : Int) * (12615690976666215735214173587246123036243372223015886014728250629622049915205396259316762717604105504778671313670358089674508 : Int) * (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 : Int) = (739458547286402055813425002409689945379388147908626968364236504768613178228994870555334517960813351914764439750814479028746964122008484 : Int) * 2257637448675 * 12612855898396741554201760437434560368773892690380170678388396461793122979837811309862611862634027375087893916416168212890625 := rfl
  have hBridge21 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0) = N3.frac (739458547286402055813425002409689945379388147908626968364236504768613178228994870555334517960813351914764439750814479028746964122008484) (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (739458547286402055813425002409689945379388147908626968364236504768613178228994870555334517960813351914764439750814479028746964122008484 : Int) * (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 : Int) = (1478917094572804111626850004819379890758776295817253936728473009537226356457989741110669035921626703829528879501628958057493928244016968 : Int) * 1 * 28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) = N3.frac (1478917094572804111626850004819379890758776295817253936728473009537226356457989741110669035921626703829528879501628958057493928244016968) (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39582626152860442354786039828696227748744143124107370178377938100788518811380034097082208316011897540902321603216749230370568070076259912011067569255828857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58614193123 : Int) * (1644498534957289826524860643120171959149793407971582179389144664222574454128332839380857306628690818688051234977137734621546404721 : Int) * (39582626152860442354786039828696227748744143124107370178377938100788518811380034097082208316011897540902321603216749230370568070076259912011067569255828857421875 : Int) = (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683 : Int) * 2257637448675 * 17532764694389418272119829975027656661903703006490159286637187541154046812701989030130742994600453677249162714576642864949206023373663425445556640625 := rfl
  have hBridge31 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) = N3.frac (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683) (39582626152860442354786039828696227748744143124107370178377938100788518811380034097082208316011897540902321603216749230370568070076259912011067569255828857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2257637448675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (58614193123 : Int) * (58614193123 : Int) * (5096926849659763259255625 : Int) = (3435623635460340493129 : Int) * 2257637448675 * 2257637448675 := rfl
  have hBridge36 : (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) = N3.frac (3435623635460340493129) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G020082F00LogY ^ 2) = (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogY) := pow_two q11EdgeS001G020082F00LogY
  have hBridge38 : (q11EdgeS001G020082F00LogY ^ 2) = N3.frac (3435623635460340493129) (5096926849659763259255625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5096926849659763259255625 - (3435623635460340493129 : Int) * 1) * (5096926849659763259255625 : Int) = (5093491226024302918762496 : Int) * 1 * 5096926849659763259255625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2)) = N3.frac (5093491226024302918762496) (5096926849659763259255625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39582626152860442354786039828696227748744143124107370178377938100788518811380034097082208316011897540902321603216749230370568070076259912011067569255828857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5096926849659763259255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39555945172345009649664199282736214423289162259223984297141563946188094170557397792167557739093392957661209974318696895834779996308604190720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5093491226024302918762496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683 : Int) * 5096926849659763259255625 * (39555945172345009649664199282736214423289162259223984297141563946188094170557397792167557739093392957661209974318696895834779996308604190720000000000000000000000 : Int) = (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683 : Int) * 39582626152860442354786039828696227748744143124107370178377938100788518811380034097082208316011897540902321603216749230370568070076259912011067569255828857421875 * (5093491226024302918762496 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))) = N3.frac (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683) (39555945172345009649664199282736214423289162259223984297141563946188094170557397792167557739093392957661209974318696895834779996308604190720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39555945172345009649664199282736214423289162259223984297141563946188094170557397792167557739093392957661209974318696895834779996308604190720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683 : Int) * (19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 : Int) = (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683 : Int) * 1 * 39555945172345009649664199282736214423289162259223984297141563946188094170557397792167557739093392957661209974318696895834779996308604190720000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2)))) = N3.frac (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683) (19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G020082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G020082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G020082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G020082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((289531455225 : Int) * 1099511627776 - (1158125820899 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G020082F00LogUp - q11EdgeS001G020082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158125820899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158125820899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158125820899 : Int) = (1 : Int) * 1099511627776 * (1158125820899 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G020082F00LogUp - q11EdgeS001G020082F00LogDown) / q11EdgeS001G020082F00LogDown) = N3.frac (1) (1158125820899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1478917094572804111626850004819379890758776295817253936728473009537226356457989741110669035921626703829528879501628958057493928244016968 : Int) * 19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 - (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683 : Int) * 28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875) * (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 : Int) = (11299276867835897943130631334892577644822950894557436074516718326776573237681257944166811063894525943210685880198114699418969085122462562258954342895940736777679 : Int) * 28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 * 19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) = N3.frac (11299276867835897943130631334892577644822950894557436074516718326776573237681257944166811063894525943210685880198114699418969085122462562258954342895940736777679) (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G020082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11299276867835897943130631334892577644822950894557436074516718326776573237681257944166811063894525943210685880198114699418969085122462562258954342895940736777679 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000) * (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 : Int) = (463697792732648833788174966077363636701631506131584227029042239361173693258213331334758980469045244175460420316308175576212463233347147245527699749265479856946639 : Int) * 217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) + ((q11EdgeS001G020082F00LogK : Rat) * L2.lo)) = N3.frac (463697792732648833788174966077363636701631506131584227029042239361173693258213331334758980469045244175460420316308175576212463233347147245527699749265479856946639) (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1478917094572804111626850004819379890758776295817253936728473009537226356457989741110669035921626703829528879501628958057493928244016968 : Int) * 19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 + (96390954718477152448611349696507740510575257700398645558580555518526967710524405673492509920039711699238412579468603666878044283223012933683 : Int) * 28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875) * (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) = (2259855373567179589050246467739814999738480117576121273149874799237068687994006033114880870705212573605504219687797671360442832374154368586054263425369404263741 : Int) * 28475255810961844625361416660163312833228958231458120246167823348727023279861549790894286910328875128333540075336851703670024871826171875 * 19777972586172504824832099641368107211644581129611992148570781973094047085278698896083778869546696478830604987159348447917389998154302095360000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) = N3.frac (2259855373567179589050246467739814999738480117576121273149874799237068687994006033114880870705212573605504219687797671360442832374154368586054263425369404263741) (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158125820899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2259855373567179589050246467739814999738480117576121273149874799237068687994006033114880870705212573605504219687797671360442832374154368586054263425369404263741 : Int) * 1158125820899 + (1 : Int) * 43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000) * (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) = (2259855373604750238891904860613725473487665952984833611894480277591273238325486435511584413517812873393721585175616533216231014160019985994054263425369404263741 : Int) * 43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 * 1158125820899 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) + ((q11EdgeS001G020082F00LogUp - q11EdgeS001G020082F00LogDown) / q11EdgeS001G020082F00LogDown)) = N3.frac (2259855373604750238891904860613725473487665952984833611894480277591273238325486435511584413517812873393721585175616533216231014160019985994054263425369404263741) (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G020082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2259855373604750238891904860613725473487665952984833611894480277591273238325486435511584413517812873393721585175616533216231014160019985994054263425369404263741 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000) * (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Int) = (92739558546567337408031306428176675816693268858023221310396438719926136390612468274652439005310795932557821412936636905335211836720208622404058118687095622126909 : Int) * 43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) + ((q11EdgeS001G020082F00LogUp - q11EdgeS001G020082F00LogDown) / q11EdgeS001G020082F00LogDown)) + ((q11EdgeS001G020082F00LogK : Rat) * L2.hi)) = N3.frac (92739558546567337408031306428176675816693268858023221310396438719926136390612468274652439005310795932557821412936636905335211836720208622404058118687095622126909) (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343475402253 : Int) * 217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 ≤ (463697792732648833788174966077363636701631506131584227029042239361173693258213331334758980469045244175460420316308175576212463233347147245527699749265479856946639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189390468382457219356950778887788289427977574318467768431642670302425026108065324462420836508511761608520884939607988092221657467291474104994817877138668062244864 rfl
  have hInt114 : (463697792732648833788174966077363636701631506131584227029042239361173693258213331334758980469045244175460420316308175576212463233347147245527699749265479856946639 : Int) * 1099511627776 < ((2343475402253 : Int)+1) * 217557698447897553073153096055049179328090392425731913634278601704034517938065687856921567565013661267136654858752832927091289979697323048960000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28167230065440333716202317167260889900112818107264145202635931401609491830000363394500731056501899658615769919144844834869632512405848943965182122861331937755135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) + ((q11EdgeS001G020082F00LogK : Rat) * L2.lo))) = N3.frac (2343475402253) 1099511627776 := root129_rdn_cert (2343475402253 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343475402255 : Int)-1) * 43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 < (92739558546567337408031306428176675816693268858023221310396438719926136390612468274652439005310795932557821412936636905335211836720208622404058118687095622126909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35675920960765293266014048199227469474558475709833454526031633407011056429366701868101717591135817797518168816730577651830586428092137194588711490521117841424383 rfl
  have hInt118 : (92739558546567337408031306428176675816693268858023221310396438719926136390612468274652439005310795932557821412936636905335211836720208622404058118687095622126909 : Int) * 1099511627776 ≤ (2343475402255 : Int) * 43511539689579510614630619211009835865618078485146382726855720340806903587613137571384313513002732253427330971750566585418257995939464609792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7835618728814217348616571011782366391059602775312928200824086933795847158246435703282595921866914455909162155019988933587671567847327415203288509478882158575616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) + ((q11EdgeS001G020082F00LogUp - q11EdgeS001G020082F00LogDown) / q11EdgeS001G020082F00LogDown)) + ((q11EdgeS001G020082F00LogK : Rat) * L2.hi))) = N3.frac (2343475402255) 1099511627776 := root129_rup_cert (2343475402255 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G020082F00LogPositive.lo = N3.frac (2343475402253) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G020082F00LogPositive.hi = N3.frac (2343475402255) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343475402253 : Int) * 1099511627776 = (2343475402253 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) + ((q11EdgeS001G020082F00LogK : Rat) * L2.lo))) = q11EdgeS001G020082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343475402255 : Int) * 1099511627776 = (2343475402255 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F00LogY * q11EdgeS001G020082F00LogP6) / ((1 : Rat) - (q11EdgeS001G020082F00LogY ^ 2))))) + ((q11EdgeS001G020082F00LogUp - q11EdgeS001G020082F00LogDown) / q11EdgeS001G020082F00LogDown)) + ((q11EdgeS001G020082F00LogK : Rat) * L2.hi))) = q11EdgeS001G020082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G020082F00LogValue : QI := ⟨((2343475402253 : Rat) / 1099511627776), ((2343475402255 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F00LogValue_exact : logI q11EdgeS001G020082F00LogArgument = q11EdgeS001G020082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082F00LogArgument q11EdgeS001G020082F00LogK q11EdgeS001G020082F00LogPositive q11EdgeS001G020082F00LogValue q11EdgeS001G020082F00LogK_exact q11EdgeS001G020082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F00LogArgument = N3.frac (211571350260421694163497554044429189476019081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (211571350260421694163497554044429189476019081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211571350260421694163497554044429189476019080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F00LogPositive.lo = N3.frac (2343475402253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082F00LogPositive.hi = N3.frac (2343475402255) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082F00LogValue.lo = N3.frac (2343475402253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082F00LogValue.hi = N3.frac (2343475402255) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343475402253 : Int) * 1099511627776 = (2343475402253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082F00LogPositive.lo = q11EdgeS001G020082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343475402255 : Int) * 1099511627776 = (2343475402255 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082F00LogPositive.hi = q11EdgeS001G020082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082F00AtanMagnitude : Rat := ((4845257137820532445247 : Rat) / 177231698950000000000)
def q11EdgeS001G020082F00AtanReduced : Rat := ((177231698950000000000 : Rat) / 4845257137820532445247)
def q11EdgeS001G020082F00AtanRatio : Rat := ((177231698950000000000 : Rat) / 4845257137820532445247)
def q11EdgeS001G020082F00AtanDown : Rat := ((40218363703 : Rat) / 1099511627776)
def q11EdgeS001G020082F00AtanUp : Rat := ((5027295463 : Rat) / 137438953472)
def q11EdgeS001G020082F00AtanIndex : Nat := 0
theorem q11EdgeS001G020082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082F00AtanArgument = q11EdgeS001G020082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082F00AtanArgument = N3.frac (4845257137820532445247) (177231698950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (0 : Int) * 177231698950000000000 ≤ (4845257137820532445247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845257137820532445247 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082F00AtanMagnitude = N3.frac (4845257137820532445247) (177231698950000000000) := rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845257137820532445247 : Int) * 177231698950000000000 = (4845257137820532445247 : Int) * 177231698950000000000 := rfl
  have hBridge11 : q11EdgeS001G020082F00AtanArgument = q11EdgeS001G020082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082F00AtanMagnitude = q11EdgeS001G020082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G020082F00AtanMagnitude = N3.frac (4845257137820532445247) (177231698950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (1 : Int) * 177231698950000000000 < (4845257137820532445247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668025438870532445246 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 177231698950000000000 * (4845257137820532445247 : Int) = (177231698950000000000 : Int) * 1 * (4845257137820532445247 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082F00AtanMagnitude) = N3.frac (177231698950000000000) (4845257137820532445247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082F00AtanReduced = N3.frac (177231698950000000000) (4845257137820532445247) := rfl
  have hInt14 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (177231698950000000000 : Int) * 4845257137820532445247 = (177231698950000000000 : Int) * 4845257137820532445247 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082F00AtanMagnitude) = q11EdgeS001G020082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082F00AtanIndex_exact : atIdx q11EdgeS001G020082F00AtanReduced = q11EdgeS001G020082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G020082F00AtanReduced = N3.frac (177231698950000000000) (4845257137820532445247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4845257137820532445247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4845257137820532445246 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (177231698950000000000 : Int) * 8 < (1 : Int) * 4845257137820532445247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3427403546220532445246 rfl
  have hBridge13 : q11EdgeS001G020082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082F00AtanIndex]
theorem q11EdgeS001G020082F00AtanRatio_exact : (q11EdgeS001G020082F00AtanReduced - (q11EdgeS001G020082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082F00AtanReduced * ((q11EdgeS001G020082F00AtanIndex : Rat) / 4)) = q11EdgeS001G020082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G020082F00AtanReduced = N3.frac (177231698950000000000) (4845257137820532445247) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((177231698950000000000 : Int) * 1 - (0 : Int) * 4845257137820532445247) * (4845257137820532445247 : Int) = (177231698950000000000 : Int) * 4845257137820532445247 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082F00AtanReduced - ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (177231698950000000000) (4845257137820532445247) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177231698950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4845257137820532445247 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082F00AtanReduced * ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082F00AtanReduced * ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (177231698950000000000 : Int) * 1 * (4845257137820532445247 : Int) = (177231698950000000000 : Int) * 4845257137820532445247 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F00AtanReduced - ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F00AtanReduced * ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (177231698950000000000) (4845257137820532445247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082F00AtanRatio = N3.frac (177231698950000000000) (4845257137820532445247) := rfl
  have hInt35 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4845257137820532445247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (177231698950000000000 : Int) * 4845257137820532445247 = (177231698950000000000 : Int) * 4845257137820532445247 := rfl
  have hBridge38 : ((q11EdgeS001G020082F00AtanReduced - ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F00AtanReduced * ((q11EdgeS001G020082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082F00AtanDown_exact : rdn q11EdgeS001G020082F00AtanRatio = q11EdgeS001G020082F00AtanDown := by
  have hBridge1 : q11EdgeS001G020082F00AtanRatio = N3.frac (177231698950000000000) (4845257137820532445247) := rfl
  have hInt2 : 0 < (4845257137820532445247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40218363703 : Int) * 4845257137820532445247 ≤ (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597519411144220330359 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 < ((40218363703 : Int)+1) * 4845257137820532445247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2247737726676312114887 rfl
  have hBridge5 : (rdn q11EdgeS001G020082F00AtanRatio) = N3.frac (40218363703) 1099511627776 := root129_rdn_cert (40218363703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40218363703 : Int) * 1099511627776 = (40218363703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082F00AtanRatio) = q11EdgeS001G020082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082F00AtanUp_exact : rup q11EdgeS001G020082F00AtanRatio = q11EdgeS001G020082F00AtanUp := by
  have hBridge1 : q11EdgeS001G020082F00AtanRatio = N3.frac (177231698950000000000) (4845257137820532445247) := rfl
  have hInt2 : 0 < (4845257137820532445247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40218363704 : Int)-1) * 4845257137820532445247 < (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2597519411144220330358 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 ≤ (40218363704 : Int) * 4845257137820532445247 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2247737726676312114888 rfl
  have hBridge5 : (rup q11EdgeS001G020082F00AtanRatio) = N3.frac (40218363704) 1099511627776 := root129_rup_cert (40218363704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F00AtanUp = N3.frac (5027295463) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40218363704 : Int) * 137438953472 = (5027295463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082F00AtanRatio) = q11EdgeS001G020082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082F00AtanH0 : Rat := ((1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G020082F00AtanH1 : Rat := ((352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G020082F00AtanH2 : Rat := ((174750864373507745266944930180513267732547689583907838697715536176777242659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G020082F00AtanH3 : Rat := ((144538256676047683031216060385731553125285885920159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G020082F00AtanH4 : Rat := ((13283626364750399830918055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G020082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F00AtanP1 : Rat := ((1617516778946787872209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G020082F00AtanP2 : Rat := ((2616360530174391821906362120166045714539681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G020082F00AtanP3 : Rat := ((4232007057331192457174952247075606554974780956106265587887625329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G020082F00AtanP4 : Rat := ((6845342423854424659211602921726938430458384336309391784419973369884433230245723581761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G020082F00AtanP5 : Rat := ((11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G020082F00AtanP6 : Rat := ((17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G020082F00AtanH6_exact : hsum (-q11EdgeS001G020082F00AtanDown ^ 2) 6 0 = q11EdgeS001G020082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge8 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (-1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082F00AtanH5_exact : hsum (-q11EdgeS001G020082F00AtanDown ^ 2) 5 1 = q11EdgeS001G020082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge8 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (-1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1617516778946787872209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH6)) = q11EdgeS001G020082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F00AtanDown ^ 2) 5 0 q11EdgeS001G020082F00AtanH6 q11EdgeS001G020082F00AtanH5 q11EdgeS001G020082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad787950c818eb10 : q11EdgeS001G020082F00AtanH4 = N3.frac (13283626364750399830918055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanH4_exact : hsum (-q11EdgeS001G020082F00AtanDown ^ 2) 4 2 = q11EdgeS001G020082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge8 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (-1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F00AtanH4 = N3.frac (13283626364750399830918055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad787950c818eb10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1617516778946787872209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1617516778946787872209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH5) = N3.frac (-1617516778946787872209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1617516778946787872209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283626364750399830918055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH5)) = N3.frac (13283626364750399830918055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283626364750399830918055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283626364750399830918055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH5)) = q11EdgeS001G020082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F00AtanDown ^ 2) 4 1 q11EdgeS001G020082F00AtanH5 q11EdgeS001G020082F00AtanH4 q11EdgeS001G020082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be94f4f78428fbbc : q11EdgeS001G020082F00AtanH3 = N3.frac (144538256676047683031216060385731553125285885920159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanH3_exact : hsum (-q11EdgeS001G020082F00AtanDown ^ 2) 3 3 = q11EdgeS001G020082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge8 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (-1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F00AtanH3 = N3.frac (144538256676047683031216060385731553125285885920159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be94f4f78428fbbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F00AtanH4 = N3.frac (13283626364750399830918055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad787950c818eb10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1617516778946787872209 : Int) * (13283626364750399830918055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21486488530243695849819721882923688664490833495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH4) = N3.frac (-21486488530243695849819721882923688664490833495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21486488530243695849819721882923688664490833495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144538256676047683031216060385731553125285885920159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH4)) = N3.frac (144538256676047683031216060385731553125285885920159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144538256676047683031216060385731553125285885920159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144538256676047683031216060385731553125285885920159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH4)) = q11EdgeS001G020082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F00AtanDown ^ 2) 3 2 q11EdgeS001G020082F00AtanH4 q11EdgeS001G020082F00AtanH3 q11EdgeS001G020082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5dbd4be078a0568 : q11EdgeS001G020082F00AtanH2 = N3.frac (174750864373507745266944930180513267732547689583907838697715536176777242659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanH2_exact : hsum (-q11EdgeS001G020082F00AtanDown ^ 2) 2 4 = q11EdgeS001G020082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge8 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (-1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F00AtanH2 = N3.frac (174750864373507745266944930180513267732547689583907838697715536176777242659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5dbd4be078a0568
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F00AtanH3 = N3.frac (144538256676047683031216060385731553125285885920159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be94f4f78428fbbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1617516778946787872209 : Int) * (144538256676047683031216060385731553125285885920159 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-33399007910460672360304478607133066874643241355687631264695550238423033 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH3) = N3.frac (-33399007910460672360304478607133066874643241355687631264695550238423033) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-33399007910460672360304478607133066874643241355687631264695550238423033 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174750864373507745266944930180513267732547689583907838697715536176777242659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH3)) = N3.frac (174750864373507745266944930180513267732547689583907838697715536176777242659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174750864373507745266944930180513267732547689583907838697715536176777242659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174750864373507745266944930180513267732547689583907838697715536176777242659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH3)) = q11EdgeS001G020082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F00AtanDown ^ 2) 2 3 q11EdgeS001G020082F00AtanH3 q11EdgeS001G020082F00AtanH2 q11EdgeS001G020082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c93219d30b67f5b : q11EdgeS001G020082F00AtanH1 = N3.frac (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanH1_exact : hsum (-q11EdgeS001G020082F00AtanDown ^ 2) 1 5 = q11EdgeS001G020082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge8 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (-1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F00AtanH1 = N3.frac (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c93219d30b67f5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F00AtanH2 = N3.frac (174750864373507745266944930180513267732547689583907838697715536176777242659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5dbd4be078a0568
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1617516778946787872209 : Int) * (174750864373507745266944930180513267732547689583907838697715536176777242659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-282662455259603235729110455339890760356590127619099133015039685204969246015482321158088675363731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH2) = N3.frac (-282662455259603235729110455339890760356590127619099133015039685204969246015482321158088675363731) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-282662455259603235729110455339890760356590127619099133015039685204969246015482321158088675363731 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH2)) = N3.frac (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH2)) = q11EdgeS001G020082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F00AtanDown ^ 2) 1 4 q11EdgeS001G020082F00AtanH2 q11EdgeS001G020082F00AtanH1 q11EdgeS001G020082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b623df4e54627b93 : q11EdgeS001G020082F00AtanH0 = N3.frac (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanH0_exact : hsum (-q11EdgeS001G020082F00AtanDown ^ 2) 0 6 = q11EdgeS001G020082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge8 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (-1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F00AtanH0 = N3.frac (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b623df4e54627b93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F00AtanH1 = N3.frac (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c93219d30b67f5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1617516778946787872209 : Int) * (352155198471690560359449471062636208149089656061228607908246825605461285507790208432630655669171309 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-569616942321295710453981224652833602505496697781003290287754998485841800056872300479743707757520397069121648686421251581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH1) = N3.frac (-569616942321295710453981224652833602505496697781003290287754998485841800056872300479743707757520397069121648686421251581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-569616942321295710453981224652833602505496697781003290287754998485841800056872300479743707757520397069121648686421251581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH1)) = N3.frac (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F00AtanDown ^ 2)) * q11EdgeS001G020082F00AtanH1)) = q11EdgeS001G020082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F00AtanDown ^ 2) 0 5 q11EdgeS001G020082F00AtanH1 q11EdgeS001G020082F00AtanH0 q11EdgeS001G020082F00AtanH1_exact hBridge33
theorem q11EdgeS001G020082F00AtanP0_exact : (q11EdgeS001G020082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4693ab6ec5022a0e : q11EdgeS001G020082F00AtanP1 = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanP1_exact : (q11EdgeS001G020082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G020082F00AtanP1 = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4693ab6ec5022a0e
  have hBridge2 : q11EdgeS001G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge10 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1617516778946787872209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00AtanP0 * (q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1617516778946787872209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1617516778946787872209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F00AtanP0 * (q11EdgeS001G020082F00AtanDown ^ 2)) = q11EdgeS001G020082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00AtanDown ^ 2) 0 q11EdgeS001G020082F00AtanP0 q11EdgeS001G020082F00AtanP1 q11EdgeS001G020082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1f32aa1ded8cf7c : q11EdgeS001G020082F00AtanP2 = N3.frac (2616360530174391821906362120166045714539681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanP2_exact : (q11EdgeS001G020082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G020082F00AtanP2 = N3.frac (2616360530174391821906362120166045714539681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1f32aa1ded8cf7c
  have hBridge2 : q11EdgeS001G020082F00AtanP1 = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4693ab6ec5022a0e
  have hBridge3 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge10 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1617516778946787872209 : Int) * (1617516778946787872209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2616360530174391821906362120166045714539681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00AtanP1 * (q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (2616360530174391821906362120166045714539681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2616360530174391821906362120166045714539681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2616360530174391821906362120166045714539681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F00AtanP1 * (q11EdgeS001G020082F00AtanDown ^ 2)) = q11EdgeS001G020082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00AtanDown ^ 2) 1 q11EdgeS001G020082F00AtanP1 q11EdgeS001G020082F00AtanP2 q11EdgeS001G020082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4369e152ee424573 : q11EdgeS001G020082F00AtanP3 = N3.frac (4232007057331192457174952247075606554974780956106265587887625329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanP3_exact : (q11EdgeS001G020082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G020082F00AtanP3 = N3.frac (4232007057331192457174952247075606554974780956106265587887625329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4369e152ee424573
  have hBridge2 : q11EdgeS001G020082F00AtanP2 = N3.frac (2616360530174391821906362120166045714539681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1f32aa1ded8cf7c
  have hBridge3 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge10 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2616360530174391821906362120166045714539681 : Int) * (1617516778946787872209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4232007057331192457174952247075606554974780956106265587887625329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00AtanP2 * (q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (4232007057331192457174952247075606554974780956106265587887625329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4232007057331192457174952247075606554974780956106265587887625329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4232007057331192457174952247075606554974780956106265587887625329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F00AtanP2 * (q11EdgeS001G020082F00AtanDown ^ 2)) = q11EdgeS001G020082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00AtanDown ^ 2) 2 q11EdgeS001G020082F00AtanP2 q11EdgeS001G020082F00AtanP3 q11EdgeS001G020082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5d39f076a1fe961 : q11EdgeS001G020082F00AtanP4 = N3.frac (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanP4_exact : (q11EdgeS001G020082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G020082F00AtanP4 = N3.frac (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5d39f076a1fe961
  have hBridge2 : q11EdgeS001G020082F00AtanP3 = N3.frac (4232007057331192457174952247075606554974780956106265587887625329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4369e152ee424573
  have hBridge3 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge10 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4232007057331192457174952247075606554974780956106265587887625329 : Int) * (1617516778946787872209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00AtanP3 * (q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F00AtanP3 * (q11EdgeS001G020082F00AtanDown ^ 2)) = q11EdgeS001G020082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00AtanDown ^ 2) 3 q11EdgeS001G020082F00AtanP3 q11EdgeS001G020082F00AtanP4 q11EdgeS001G020082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c07447ca318f261 : q11EdgeS001G020082F00AtanP5 = N3.frac (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanP5_exact : (q11EdgeS001G020082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G020082F00AtanP5 = N3.frac (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c07447ca318f261
  have hBridge2 : q11EdgeS001G020082F00AtanP4 = N3.frac (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5d39f076a1fe961
  have hBridge3 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge10 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6845342423854424659211602921726938430458384336309391784419973369884433230245723581761 : Int) * (1617516778946787872209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00AtanP4 * (q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F00AtanP4 * (q11EdgeS001G020082F00AtanDown ^ 2)) = q11EdgeS001G020082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00AtanDown ^ 2) 4 q11EdgeS001G020082F00AtanP4 q11EdgeS001G020082F00AtanP5 q11EdgeS001G020082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2cdc3df643b0bf5d : q11EdgeS001G020082F00AtanP6 = N3.frac (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanP6_exact : (q11EdgeS001G020082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G020082F00AtanP6 = N3.frac (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2cdc3df643b0bf5d
  have hBridge2 : q11EdgeS001G020082F00AtanP5 = N3.frac (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c07447ca318f261
  have hBridge3 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40218363703 : Int) * (40218363703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1617516778946787872209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F00AtanDown ^ 2) = (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanDown) := pow_two q11EdgeS001G020082F00AtanDown
  have hBridge10 : (q11EdgeS001G020082F00AtanDown ^ 2) = N3.frac (1617516778946787872209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11072456228220806503834829305631997127585478507042479632572969631575202895056520814544953498255071431180049 : Int) * (1617516778946787872209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F00AtanP5 * (q11EdgeS001G020082F00AtanDown ^ 2)) = N3.frac (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F00AtanP5 * (q11EdgeS001G020082F00AtanDown ^ 2)) = q11EdgeS001G020082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F00AtanDown ^ 2) 5 q11EdgeS001G020082F00AtanP5 q11EdgeS001G020082F00AtanP6 q11EdgeS001G020082F00AtanP5_exact hBridge19
def q11EdgeS001G020082F00AtanSeries : QI := ⟨((807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Rat) / (6435 * 2 ^ 520)), ((807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G020082F00AtanShifted : QI := ⟨((807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Rat) / (6435 * 2 ^ 520)), ((807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G020082F00AtanPositive : QI := ⟨((646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651 : Rat) / (122737884521484375 * 2 ^ 520)), ((646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G020082F00AtanValue : QI := ⟨((1686908385191 : Rat) / 1099511627776), ((1686908385193 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_301631eb987e322d : q11EdgeS001G020082F00AtanSeries.lo = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cc53c45c00d0472 : q11EdgeS001G020082F00AtanSeries.hi = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanSeries_exact : atser q11EdgeS001G020082F00AtanRatio = q11EdgeS001G020082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082F00AtanRatio q11EdgeS001G020082F00AtanDown q11EdgeS001G020082F00AtanUp q11EdgeS001G020082F00AtanH0 q11EdgeS001G020082F00AtanP6 q11EdgeS001G020082F00AtanSeries
    q11EdgeS001G020082F00AtanDown_exact q11EdgeS001G020082F00AtanUp_exact q11EdgeS001G020082F00AtanH0_exact q11EdgeS001G020082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F00AtanDown = N3.frac (40218363703) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F00AtanUp = N3.frac (5027295463) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G020082F00AtanH0 = N3.frac (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b623df4e54627b93
  have hBridge7 : q11EdgeS001G020082F00AtanP6 = N3.frac (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2cdc3df643b0bf5d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40218363703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40218363703 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (40218363703 : Int) * (1277644072710698456169226008916838044190698870752684635560888626489134731098279519041194706165910706163702948477823587969539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (51384753999261047609374535742624513542008713473682860036647826182016140593079710334354682532218813440713369039134579290831334787242917 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanH0) = N3.frac (51384753999261047609374535742624513542008713473682860036647826182016140593079710334354682532218813440713369039134579290831334787242917) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40218363703 : Int) * (17909883733301018881088824830213531684581353614713457057859905001256351296915556685810708785450907784713971671032384970682358241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (720306217864343830140100465670385040442607156968599548081481974161556608398085600868648385345482004137140536491219128242414075822277326423 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanP6) = N3.frac (720306217864343830140100465670385040442607156968599548081481974161556608398085600868648385345482004137140536491219128242414075822277326423) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (720306217864343830140100465670385040442607156968599548081481974161556608398085600868648385345482004137140536491219128242414075822277326423 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (720306217864343830140100465670385040442607156968599548081481974161556608398085600868648385345482004137140536491219128242414075822277326423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanP6) / (13 : Rat)) = N3.frac (720306217864343830140100465670385040442607156968599548081481974161556608398085600868648385345482004137140536491219128242414075822277326423) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((51384753999261047609374535742624513542008713473682860036647826182016140593079710334354682532218813440713369039134579290831334787242917 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (720306217864343830140100465670385040442607156968599548081481974161556608398085600868648385345482004137140536491219128242414075822277326423 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanH0) - ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanP6) / (13 : Rat))) = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((51384753999261047609374535742624513542008713473682860036647826182016140593079710334354682532218813440713369039134579290831334787242917 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (720306217864343830140100465670385040442607156968599548081481974161556608398085600868648385345482004137140536491219128242414075822277326423 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (807564625975285832503639939403199964598958798983632718124220364588643448747581629178073474094261888815755669469091592399603438450288219505732216873123234599481 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanH0) + ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanP6) / (13 : Rat))) = N3.frac (807564625975285832503639939403199964598958798983632718124220364588643448747581629178073474094261888815755669469091592399603438450288219505732216873123234599481) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5027295463 : Int) * 1099511627776 - (40218363703 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G020082F00AtanUp - q11EdgeS001G020082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((807564625975285832503639939403199964598958798983632718124220364588643448747581629178073474094261888815755669469091592399603438450288219505732216873123234599481 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanH0) + ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F00AtanUp - q11EdgeS001G020082F00AtanDown)) = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082F00AtanSeries.lo = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_301631eb987e322d
  have hBridge52 : q11EdgeS001G020082F00AtanSeries.hi = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cc53c45c00d0472
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanH0) - ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanP6) / (13 : Rat))) = q11EdgeS001G020082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanH0) + ((q11EdgeS001G020082F00AtanDown * q11EdgeS001G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F00AtanUp - q11EdgeS001G020082F00AtanDown)) = q11EdgeS001G020082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_16694986e802e9ec : q11EdgeS001G020082F00AtanShifted.lo = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ce8610e5ca05fb1 : q11EdgeS001G020082F00AtanShifted.hi = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanShifted_exact : atanS q11EdgeS001G020082F00AtanReduced = q11EdgeS001G020082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082F00AtanReduced q11EdgeS001G020082F00AtanRatio q11EdgeS001G020082F00AtanIndex q11EdgeS001G020082F00AtanSeries q11EdgeS001G020082F00AtanShifted
    q11EdgeS001G020082F00AtanIndex_exact q11EdgeS001G020082F00AtanRatio_exact q11EdgeS001G020082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F00AtanSeries.lo = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_301631eb987e322d
  have hBridge5 : q11EdgeS001G020082F00AtanSeries.hi = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cc53c45c00d0472
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082F00AtanSeries.lo) = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082F00AtanSeries.hi) = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082F00AtanShifted.lo = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16694986e802e9ec
  have hBridge17 : q11EdgeS001G020082F00AtanShifted.hi = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ce8610e5ca05fb1
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082F00AtanSeries.lo) = q11EdgeS001G020082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082F00AtanSeries.hi) = q11EdgeS001G020082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d9458065fa0fe49e : q11EdgeS001G020082F00AtanPositive.lo = N3.frac (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79fade65cbcf6b2a : q11EdgeS001G020082F00AtanPositive.hi = N3.frac (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F00AtanPositive_exact : atanP q11EdgeS001G020082F00AtanMagnitude = q11EdgeS001G020082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082F00AtanMagnitude q11EdgeS001G020082F00AtanReduced q11EdgeS001G020082F00AtanShifted q11EdgeS001G020082F00AtanPositive
    q11EdgeS001G020082F00AtanReduced_exact q11EdgeS001G020082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F00AtanMagnitude = N3.frac (4845257137820532445247) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (1 : Int) * 177231698950000000000 < (4845257137820532445247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668025438870532445246 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082F00AtanShifted.lo = N3.frac (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16694986e802e9ec
  have hBridge24 : q11EdgeS001G020082F00AtanShifted.hi = N3.frac (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ce8610e5ca05fb1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (807564625995374284424923349412140542772677824161124947172269453944422123782770896317378665859736058588969240303505078701369690068620427229228436989069211882041 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F00AtanShifted.hi) = N3.frac (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (807564625975285831790536783717499572760259337969951528086039279189729896146914474758132431780157143955793767977064408303834307323981282545742281809068681440711 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F00AtanShifted.lo) = N3.frac (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082F00AtanPositive.lo = N3.frac (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9458065fa0fe49e
  have hBridge46 : q11EdgeS001G020082F00AtanPositive.hi = N3.frac (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79fade65cbcf6b2a
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F00AtanShifted.hi) = q11EdgeS001G020082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F00AtanShifted.lo) = q11EdgeS001G020082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082F00AtanValue_exact : atanI q11EdgeS001G020082F00AtanArgument = q11EdgeS001G020082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082F00AtanArgument q11EdgeS001G020082F00AtanMagnitude q11EdgeS001G020082F00AtanPositive q11EdgeS001G020082F00AtanValue
    q11EdgeS001G020082F00AtanMagnitude_exact q11EdgeS001G020082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F00AtanArgument = N3.frac (4845257137820532445247) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (0 : Int) * 177231698950000000000 ≤ (4845257137820532445247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845257137820532445247 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F00AtanPositive.lo = N3.frac (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9458065fa0fe49e
  have hBridge10 : q11EdgeS001G020082F00AtanPositive.hi = N3.frac (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79fade65cbcf6b2a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1686908385191 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58869873952405587493080499477752629331803766930225169768135500516649131326714034861019401389226808955843894443260199577213900242986989606860878309846999908587535535676850176 rfl
  have hInt13 : (646350440817299761901470980163140696728089535996265312176926493595994423959417018690478638897311124487201559101787873710450900671328673842651894131085523751198091321483468651 : Int) * 1099511627776 < ((1686908385191 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 362415497283827871177617014503959381558478064395517268638364098557323288270567580352457459493117056069475221803956781561672360674468460479102503190905691291412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G020082F00AtanPositive.lo) = N3.frac (1686908385191) 1099511627776 := root129_rdn_cert (1686908385191 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1686908385193 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58869891223303500449697478801740373726182578385860642334985729872861342368169989101795295955057170540204839512143733169318911647582727966750686449956813923696921888300204031 rfl
  have hInt17 : (646350440817682918730252565819344770706555375674007227545370024921253587880954224433484270535694774434781842277172048449348846784040572512603492396961263267430863856428638357 : Int) * 1099511627776 ≤ (1686908385193 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 362415480012929958221000035179971637164099252939881796071513869201111077229111626111681564927286694485114276735073247969567349269872722119212695050795877276303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G020082F00AtanPositive.hi) = N3.frac (1686908385193) 1099511627776 := root129_rup_cert (1686908385193 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082F00AtanValue.lo = N3.frac (1686908385191) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082F00AtanValue.hi = N3.frac (1686908385193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686908385191 : Int) * 1099511627776 = (1686908385191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082F00AtanPositive.lo) = q11EdgeS001G020082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686908385193 : Int) * 1099511627776 = (1686908385193 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082F00AtanPositive.hi) = q11EdgeS001G020082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082F00 : EV := ⟨⟨((388518748989 : Rat) / 1099511627776), ((388518748993 : Rat) / 1099511627776)⟩, ⟨((2343475402253 : Rat) / 2199023255552), ((2343475402255 : Rat) / 2199023255552)⟩, ⟨((1686908385191 : Rat) / 1099511627776), ((1686908385193 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082F00AtU_exact : edge q11EdgeS001G020082F00U q11EdgeS001G020082Y = q11EdgeS001G020082F00 := by
  refine q11Edge082_exact q11EdgeS001G020082F00U q11EdgeS001G020082Y q11EdgeS001G020082F00LogArgument q11EdgeS001G020082F00AtanArgument q11EdgeS001G020082F00LogValue q11EdgeS001G020082F00AtanValue q11EdgeS001G020082F00
    q11EdgeS001G020082F00LogArgument_exact q11EdgeS001G020082F00AtanArgument_exact q11EdgeS001G020082F00LogValue_exact q11EdgeS001G020082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F00U = N3.frac (14535771413461597335741) (5010781627963400045000) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (5010781627963400045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010781627963400044999 rfl
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (14535771413461597335741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14535771413461597335741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082F00LogValue.lo = N3.frac (2343475402253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082F00LogValue.hi = N3.frac (2343475402255) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2343475402253 : Int) * (2199023255552 : Int) = (2343475402253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.lo) = N3.frac (2343475402253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2343475402255 : Int) * (2199023255552 : Int) = (2343475402255 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.hi) = N3.frac (2343475402255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082F00AtanValue.lo = N3.frac (1686908385191) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082F00AtanValue.hi = N3.frac (1686908385193) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2343475402253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144452146701 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.lo) - (1 : Rat)) = N3.frac (144452146701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14535771413461597335741 : Int) * (144452146701 : Int) * (11018825328384226446458843299840000 : Int) = (2099723384629556784572249682540441 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.lo) - (1 : Rat))) = N3.frac (2099723384629556784572249682540441) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1686908385191 : Int) * (8608457287800176911295971328 : Int) = (1401438933189384141794296875 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.lo) = N3.frac (1401438933189384141794296875) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2099723384629556784572249682540441 : Int) * 8608457287800176911295971328 + (1401438933189384141794296875 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (3893565219111968486068949682540441 : Int) * 11018825328384226446458843299840000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.lo)) = N3.frac (3893565219111968486068949682540441) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2343475402255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144452146703 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.hi) - (1 : Rat)) = N3.frac (144452146703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14535771413461597335741 : Int) * (144452146703 : Int) * (11018825328384226446458843299840000 : Int) = (2099723384658628327399172877211923 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.hi) - (1 : Rat))) = N3.frac (2099723384658628327399172877211923) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1686908385193 : Int) * (8608457287800176911295971328 : Int) = (1401438933191045688971953125 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.hi) = N3.frac (1401438933191045688971953125) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2099723384658628327399172877211923 : Int) * 8608457287800176911295971328 + (1401438933191045688971953125 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (3893565219143166809283272877211923 : Int) * 11018825328384226446458843299840000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.hi)) = N3.frac (3893565219143166809283272877211923) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (388518748989 : Int) * 11018825328384226446458843299840000 ≤ (3893565219111968486068949682540441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5671803622606456890857306997129216 rfl
  have hInt80 : (3893565219111968486068949682540441 : Int) * 1099511627776 < ((388518748989 : Int)+1) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5347021705777769555601536302710783 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.lo))) = N3.frac (388518748989) 1099511627776 := root129_rdn_cert (388518748989 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((388518748993 : Int)-1) * 11018825328384226446458843299840000 < (3893565219143166809283272877211923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6918246778716041842874480483893247 rfl
  have hInt84 : (3893565219143166809283272877211923 : Int) * 1099511627776 ≤ (388518748993 : Int) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4100578549668184603584362815946752 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.hi))) = N3.frac (388518748993) 1099511627776 := root129_rup_cert (388518748993 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082F00.g.lo = N3.frac (388518748989) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (388518748989 : Int) * 1099511627776 = (388518748989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.lo))) = q11EdgeS001G020082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082F00.g.hi = N3.frac (388518748993) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (388518748993 : Int) * 1099511627776 = (388518748993 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F00AtanValue.hi))) = q11EdgeS001G020082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082F00.l.lo = N3.frac (2343475402253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2343475402253 : Int) * 2199023255552 = (2343475402253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.lo) = q11EdgeS001G020082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082F00.l.hi = N3.frac (2343475402255) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2343475402255 : Int) * 2199023255552 = (2343475402255 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F00LogValue.hi) = q11EdgeS001G020082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082F00.a.lo = N3.frac (1686908385191) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686908385191 : Int) * 1099511627776 = (1686908385191 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082F00AtanValue.lo = q11EdgeS001G020082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082F00.a.hi = N3.frac (1686908385193) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686908385193 : Int) * 1099511627776 = (1686908385193 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082F00AtanValue.hi = q11EdgeS001G020082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082F00_exact : edge (q11EdgeS001G020082X + frequencyEdge 0) q11EdgeS001G020082Y = q11EdgeS001G020082F00 := by
  rw [q11EdgeS001G020082F00U_exact]
  exact q11EdgeS001G020082F00AtU_exact

end Li2Lean.P0.Q11Data
end
