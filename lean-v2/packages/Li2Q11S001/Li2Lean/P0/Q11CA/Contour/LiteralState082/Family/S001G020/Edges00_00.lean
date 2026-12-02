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
def q11EdgeS001G020082P00U : Rat := ((10777685192489047301991 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082P00LogArgument : Rat := ((116441197784412003473873572898128676352564081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082P00AtanArgument : Rat := ((3592561730829682433997 : Rat) / 177231698950000000000)
theorem q11EdgeS001G020082P00U_exact : q11EdgeS001G020082X - pinnedEdge 0 = q11EdgeS001G020082P00U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (8 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (10777685192489047301991 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 0) = N3.frac (10777685192489047301991) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P00U = N3.frac (10777685192489047301991) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10777685192489047301991 : Int) * 5010781627963400045000 = (10777685192489047301991 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 0) = q11EdgeS001G020082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P00LogArgument_exact : q11EdgeS001G020082P00U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P00LogArgument := by
  have hBridge1 : q11EdgeS001G020082P00U = N3.frac (10777685192489047301991) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10777685192489047301991 : Int) * (10777685192489047301991 : Int) * (25107932523135541619802086076706002025000000 : Int) = (116158498108397672593951072898128676352564081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082P00U * q11EdgeS001G020082P00U) = N3.frac (116158498108397672593951072898128676352564081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00U ^ 2) = (q11EdgeS001G020082P00U * q11EdgeS001G020082P00U) := pow_two q11EdgeS001G020082P00U
  have hBridge8 : (q11EdgeS001G020082P00U ^ 2) = N3.frac (116158498108397672593951072898128676352564081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116158498108397672593951072898128676352564081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (116441197784412003473873572898128676352564081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P00U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (116441197784412003473873572898128676352564081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P00LogArgument = N3.frac (116441197784412003473873572898128676352564081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116441197784412003473873572898128676352564081 : Int) * 25107932523135541619802086076706002025000000 = (116441197784412003473873572898128676352564081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082P00U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P00AtanArgument_exact : q11EdgeS001G020082P00U / q11EdgeS001G020082Y = q11EdgeS001G020082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P00U = N3.frac (10777685192489047301991) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10777685192489047301991 : Int) * 1002156325592680009 * (177231698950000000000 : Int) = (3592561730829682433997 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P00U / q11EdgeS001G020082Y) = N3.frac (3592561730829682433997) (177231698950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P00AtanArgument = N3.frac (3592561730829682433997) (177231698950000000000) := rfl
  have hInt10 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592561730829682433997 : Int) * 177231698950000000000 = (3592561730829682433997 : Int) * 177231698950000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P00U / q11EdgeS001G020082Y) = q11EdgeS001G020082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P00LogK : Int := 2
def q11EdgeS001G020082P00LogDown : Rat := ((1274780896417 : Rat) / 1099511627776)
def q11EdgeS001G020082P00LogUp : Rat := ((637390448209 : Rat) / 549755813888)
def q11EdgeS001G020082P00LogY : Rat := ((175269268641 : Rat) / 2374292524193)
theorem q11EdgeS001G020082P00LogK_exact : logRed q11EdgeS001G020082P00LogArgument = q11EdgeS001G020082P00LogK := by
  have hBridge1 : q11EdgeS001G020082P00LogArgument = N3.frac (116441197784412003473873572898128676352564081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-453234153635168849514758601294944430469679 : Int) * 116441197784412003473873572898128676352564081 + (2101930442797469420833025388232530642727711 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P00LogArgument.num = (116441197784412003473873572898128676352564081 : Int) ∧ q11EdgeS001G020082P00LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-453234153635168849514758601294944430469679) (2101930442797469420833025388232530642727711) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116441197784412003473873572898128676352564081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116441197784412003473873572898128676352564081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116441197784412003473873572898128676352564081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116441197784412003473873572898128676352564081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (116441197784412003473873572898128676352564081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P00LogArgument / pow2z (2 : Int)) = N3.frac (116441197784412003473873572898128676352564081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100431730092542166479208344306824008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100431730092542166479208344306824008099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116441197784412003473873572898128676352564081 : Int) * 3 ≤ (4 : Int) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52403327016932655495212658532910003342307757 rfl
  have hBridge42 : (q11EdgeS001G020082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100431730092542166479208344306824008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100431730092542166479208344306824008099999999 rfl
  have hInt45 : (2 : Int) * 100431730092542166479208344306824008100000000 ≤ (116441197784412003473873572898128676352564081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148460133168151677463204030080738012857692243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116441197784412003473873572898128676352564081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G020082P00LogDown_exact : rdn (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK) = q11EdgeS001G020082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogArgument = N3.frac (116441197784412003473873572898128676352564081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116441197784412003473873572898128676352564081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (116441197784412003473873572898128676352564081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK) = N3.frac (116441197784412003473873572898128676352564081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100431730092542166479208344306824008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274780896417 : Int) * 100431730092542166479208344306824008100000000 ≤ (116441197784412003473873572898128676352564081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44909307855636877290971224737142193959513856 rfl
  have hInt18 : (116441197784412003473873572898128676352564081 : Int) * 1099511627776 < ((1274780896417 : Int)+1) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55522422236905289188237119569681814140486143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK)) = N3.frac (1274780896417) 1099511627776 := root129_rdn_cert (1274780896417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P00LogDown = N3.frac (1274780896417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274780896417 : Int) * 1099511627776 = (1274780896417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK)) = q11EdgeS001G020082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P00LogUp_exact : rup (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK) = q11EdgeS001G020082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogArgument = N3.frac (116441197784412003473873572898128676352564081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116441197784412003473873572898128676352564081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (116441197784412003473873572898128676352564081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK) = N3.frac (116441197784412003473873572898128676352564081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100431730092542166479208344306824008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274780896418 : Int)-1) * 100431730092542166479208344306824008100000000 < (116441197784412003473873572898128676352564081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44909307855636877290971224737142193959513855 rfl
  have hInt18 : (116441197784412003473873572898128676352564081 : Int) * 1099511627776 ≤ (1274780896418 : Int) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55522422236905289188237119569681814140486144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK)) = N3.frac (1274780896418) 1099511627776 := root129_rup_cert (1274780896418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P00LogUp = N3.frac (637390448209) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274780896418 : Int) * 549755813888 = (637390448209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P00LogArgument / pow2z q11EdgeS001G020082P00LogK)) = q11EdgeS001G020082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P00LogY_exact : logCoordinate q11EdgeS001G020082P00LogDown = q11EdgeS001G020082P00LogY := by
  have hBridge1 : q11EdgeS001G020082P00LogDown = N3.frac (1274780896417) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274780896417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (175269268641 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P00LogDown - (1 : Rat)) = N3.frac (175269268641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274780896417 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2374292524193 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P00LogDown + (1 : Rat)) = N3.frac (2374292524193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175269268641 : Int) * 1099511627776 * (2374292524193 : Int) = (175269268641 : Int) * 1099511627776 * (2374292524193 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P00LogDown - (1 : Rat)) / (q11EdgeS001G020082P00LogDown + (1 : Rat))) = N3.frac (175269268641) (2374292524193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P00LogDown = ((q11EdgeS001G020082P00LogDown - (1 : Rat)) / (q11EdgeS001G020082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P00LogDown = N3.frac (175269268641) (2374292524193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt23 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175269268641 : Int) * 2374292524193 = (175269268641 : Int) * 2374292524193 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P00LogDown = q11EdgeS001G020082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P00LogH0 : Rat := ((2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588 : Rat) / 2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865)
def q11EdgeS001G020082P00LogH1 : Rat := ((390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049 : Rat) / 1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155)
def q11EdgeS001G020082P00LogH2 : Rat := ((13848106708023055019511754293266649621336946173647505990113311435859584535648 : Rat) / 68970929668185291556312392253811756851794428780881130827233347063291446380865)
def q11EdgeS001G020082P00LogH3 : Rat := ((351054518634387540472283197188413160843428182362295 : Rat) / 2446964256076847993935934715421751300916619363920077)
def q11EdgeS001G020082P00LogH4 : Rat := ((62286388743596001627195668 : Rat) / 558089234053437981539823651)
def q11EdgeS001G020082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P00LogP1 : Rat := ((30719316529951025986881 : Rat) / 5637264990438767490301249)
def q11EdgeS001G020082P00LogP2 : Rat := ((943676408067322344478508531339820979984108161 : Rat) / 31778756572426597323843307992490276635280770960001)
def q11EdgeS001G020082P00LogP3 : Rat := ((28989094281267305028788221514599693363639223152194348180511671035841 : Rat) / 179145271865416341704707512347563004809855659171119820330476226138419341249)
def q11EdgeS001G020082P00LogP4 : Rat := ((890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921 : Rat) / 1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001)
def q11EdgeS001G020082P00LogP5 : Rat := ((27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401 : Rat) / 5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249)
def q11EdgeS001G020082P00LogP6 : Rat := ((840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281 : Rat) / 32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001)
theorem q11EdgeS001G020082P00LogH6_exact : hsum (q11EdgeS001G020082P00LogY ^ 2) 6 0 = q11EdgeS001G020082P00LogH6 := by
  have hBridge1 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt2 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge6 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge8 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P00LogH5_exact : hsum (q11EdgeS001G020082P00LogY ^ 2) 5 1 = q11EdgeS001G020082P00LogH5 := by
  have hBridge1 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt2 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge6 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge8 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30719316529951025986881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5637264990438767490301249 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH6)) = q11EdgeS001G020082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 5 0 q11EdgeS001G020082P00LogH6 q11EdgeS001G020082P00LogH5 q11EdgeS001G020082P00LogH6_exact hBridge32
theorem q11EdgeS001G020082P00LogH4_exact : hsum (q11EdgeS001G020082P00LogY ^ 2) 4 2 = q11EdgeS001G020082P00LogH4 := by
  have hBridge1 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt2 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge6 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge8 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogH4 = N3.frac (62286388743596001627195668) (558089234053437981539823651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62009914894826442393313739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30719316529951025986881 : Int) * (1 : Int) * (62009914894826442393313739 : Int) = (30719316529951025986881 : Int) * 5637264990438767490301249 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH5) = N3.frac (30719316529951025986881) (62009914894826442393313739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62009914894826442393313739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558089234053437981539823651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62009914894826442393313739 + (30719316529951025986881 : Int) * 9) * (558089234053437981539823651 : Int) = (62286388743596001627195668 : Int) * 9 * 62009914894826442393313739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH5)) = N3.frac (62286388743596001627195668) (558089234053437981539823651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558089234053437981539823651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558089234053437981539823651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62286388743596001627195668 : Int) * 558089234053437981539823651 = (62286388743596001627195668 : Int) * 558089234053437981539823651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH5)) = q11EdgeS001G020082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 4 1 q11EdgeS001G020082P00LogH5 q11EdgeS001G020082P00LogH4 q11EdgeS001G020082P00LogH5_exact hBridge32
theorem q11EdgeS001G020082P00LogH3_exact : hsum (q11EdgeS001G020082P00LogY ^ 2) 3 3 = q11EdgeS001G020082P00LogH3 := by
  have hBridge1 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt2 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge6 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge8 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogH3 = N3.frac (351054518634387540472283197188413160843428182362295) (2446964256076847993935934715421751300916619363920077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P00LogH4 = N3.frac (62286388743596001627195668) (558089234053437981539823651) := rfl
  have hInt19 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558089234053437981539823651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349566322296692570562276387917393042988088480560011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30719316529951025986881 : Int) * (62286388743596001627195668 : Int) * (349566322296692570562276387917393042988088480560011 : Int) = (212599476813567130000972753002873979334243114612 : Int) * 5637264990438767490301249 * 558089234053437981539823651 := rfl
  have hBridge23 : ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH4) = N3.frac (212599476813567130000972753002873979334243114612) (349566322296692570562276387917393042988088480560011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349566322296692570562276387917393042988088480560011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2446964256076847993935934715421751300916619363920077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349566322296692570562276387917393042988088480560011 + (212599476813567130000972753002873979334243114612 : Int) * 7) * (2446964256076847993935934715421751300916619363920077 : Int) = (351054518634387540472283197188413160843428182362295 : Int) * 7 * 349566322296692570562276387917393042988088480560011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH4)) = N3.frac (351054518634387540472283197188413160843428182362295) (2446964256076847993935934715421751300916619363920077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2446964256076847993935934715421751300916619363920077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2446964256076847993935934715421751300916619363920077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351054518634387540472283197188413160843428182362295 : Int) * 2446964256076847993935934715421751300916619363920077 = (351054518634387540472283197188413160843428182362295 : Int) * 2446964256076847993935934715421751300916619363920077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH4)) = q11EdgeS001G020082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 3 2 q11EdgeS001G020082P00LogH4 q11EdgeS001G020082P00LogH3 q11EdgeS001G020082P00LogH4_exact hBridge32
theorem q11EdgeS001G020082P00LogH2_exact : hsum (q11EdgeS001G020082P00LogY ^ 2) 2 4 = q11EdgeS001G020082P00LogH2 := by
  have hBridge1 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt2 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge6 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge8 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogH2 = N3.frac (13848106708023055019511754293266649621336946173647505990113311435859584535648) (68970929668185291556312392253811756851794428780881130827233347063291446380865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P00LogH3 = N3.frac (351054518634387540472283197188413160843428182362295) (2446964256076847993935934715421751300916619363920077) := rfl
  have hInt19 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2446964256076847993935934715421751300916619363920077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13794185933637058311262478450762351370358885756176226165446669412658289276173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30719316529951025986881 : Int) * (351054518634387540472283197188413160843428182362295 : Int) * (13794185933637058311262478450762351370358885756176226165446669412658289276173 : Int) = (10784154877199341649855168500859650195612083494255964933328404640259051895 : Int) * 5637264990438767490301249 * 2446964256076847993935934715421751300916619363920077 := rfl
  have hBridge23 : ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH3) = N3.frac (10784154877199341649855168500859650195612083494255964933328404640259051895) (13794185933637058311262478450762351370358885756176226165446669412658289276173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13794185933637058311262478450762351370358885756176226165446669412658289276173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68970929668185291556312392253811756851794428780881130827233347063291446380865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13794185933637058311262478450762351370358885756176226165446669412658289276173 + (10784154877199341649855168500859650195612083494255964933328404640259051895 : Int) * 5) * (68970929668185291556312392253811756851794428780881130827233347063291446380865 : Int) = (13848106708023055019511754293266649621336946173647505990113311435859584535648 : Int) * 5 * 13794185933637058311262478450762351370358885756176226165446669412658289276173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH3)) = N3.frac (13848106708023055019511754293266649621336946173647505990113311435859584535648) (68970929668185291556312392253811756851794428780881130827233347063291446380865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68970929668185291556312392253811756851794428780881130827233347063291446380865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68970929668185291556312392253811756851794428780881130827233347063291446380865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13848106708023055019511754293266649621336946173647505990113311435859584535648 : Int) * 68970929668185291556312392253811756851794428780881130827233347063291446380865 = (13848106708023055019511754293266649621336946173647505990113311435859584535648 : Int) * 68970929668185291556312392253811756851794428780881130827233347063291446380865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH3)) = q11EdgeS001G020082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 2 3 q11EdgeS001G020082P00LogH3 q11EdgeS001G020082P00LogH2 q11EdgeS001G020082P00LogH3_exact hBridge32
theorem q11EdgeS001G020082P00LogH1_exact : hsum (q11EdgeS001G020082P00LogY ^ 2) 1 5 = q11EdgeS001G020082P00LogH1 := by
  have hBridge1 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt2 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge6 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge8 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogH1 = N3.frac (390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049) (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P00LogH2 = N3.frac (13848106708023055019511754293266649621336946173647505990113311435859584535648) (68970929668185291556312392253811756851794428780881130827233347063291446380865) := rfl
  have hInt19 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68970929668185291556312392253811756851794428780881130827233347063291446380865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388807407176475462637596079178252743852161331383930261615989479597650643965144948052821205009639200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30719316529951025986881 : Int) * (13848106708023055019511754293266649621336946173647505990113311435859584535648 : Int) * (388807407176475462637596079178252743852161331383930261615989479597650643965144948052821205009639200385 : Int) = (425404373304298320322394873191364629954721145819929549171134254754197929586307660641349285324833888 : Int) * 5637264990438767490301249 * 68970929668185291556312392253811756851794428780881130827233347063291446380865 := rfl
  have hBridge23 : ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH2) = N3.frac (425404373304298320322394873191364629954721145819929549171134254754197929586307660641349285324833888) (388807407176475462637596079178252743852161331383930261615989479597650643965144948052821205009639200385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388807407176475462637596079178252743852161331383930261615989479597650643965144948052821205009639200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 388807407176475462637596079178252743852161331383930261615989479597650643965144948052821205009639200385 + (425404373304298320322394873191364629954721145819929549171134254754197929586307660641349285324833888 : Int) * 3) * (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 : Int) = (390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049 : Int) * 3 * 388807407176475462637596079178252743852161331383930261615989479597650643965144948052821205009639200385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH2)) = N3.frac (390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049) (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049 : Int) * 1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 = (390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049 : Int) * 1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH2)) = q11EdgeS001G020082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 1 4 q11EdgeS001G020082P00LogH2 q11EdgeS001G020082P00LogH1 q11EdgeS001G020082P00LogH2_exact hBridge32
theorem q11EdgeS001G020082P00LogH0_exact : hsum (q11EdgeS001G020082P00LogY ^ 2) 0 6 = q11EdgeS001G020082P00LogH0 := by
  have hBridge1 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt2 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge6 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge8 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P00LogH0 = N3.frac (2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588) (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P00LogH1 = N3.frac (390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049) (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155) := rfl
  have hInt19 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30719316529951025986881 : Int) * (390083620296388357598563263797826837742025494821390050263502882361913237753903871034745252865613702049 : Int) * (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) = (3994367401677994137513064411913993884703148476477629509238713242319848635797210868298979532140052122609892344060622038939723 : Int) * 5637264990438767490301249 * 1166422221529426387912788237534758231556483994151790784847968438792951931895434844158463615028917601155 := rfl
  have hBridge23 : ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH1) = N3.frac (3994367401677994137513064411913993884703148476477629509238713242319848635797210868298979532140052122609892344060622038939723) (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 + (3994367401677994137513064411913993884703148476477629509238713242319848635797210868298979532140052122609892344060622038939723 : Int) * 1) * (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) = (2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588 : Int) * 1 * 2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH1)) = N3.frac (2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588) (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588 : Int) * 2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 = (2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588 : Int) * 2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P00LogY ^ 2) * q11EdgeS001G020082P00LogH1)) = q11EdgeS001G020082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 0 5 q11EdgeS001G020082P00LogH1 q11EdgeS001G020082P00LogH0 q11EdgeS001G020082P00LogH1_exact hBridge32
theorem q11EdgeS001G020082P00LogP0_exact : (q11EdgeS001G020082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P00LogP0 := by
  have hBridge1 : q11EdgeS001G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P00LogP1_exact : (q11EdgeS001G020082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P00LogP1 := by
  have hBridge1 : q11EdgeS001G020082P00LogP1 = N3.frac (30719316529951025986881) (5637264990438767490301249) := rfl
  have hBridge2 : q11EdgeS001G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt4 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge8 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge10 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30719316529951025986881 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 1 * 5637264990438767490301249 := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogP0 * (q11EdgeS001G020082P00LogY ^ 2)) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30719316529951025986881 : Int) * 5637264990438767490301249 = (30719316529951025986881 : Int) * 5637264990438767490301249 := rfl
  have hBridge19 : (q11EdgeS001G020082P00LogP0 * (q11EdgeS001G020082P00LogY ^ 2)) = q11EdgeS001G020082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 0 q11EdgeS001G020082P00LogP0 q11EdgeS001G020082P00LogP1 q11EdgeS001G020082P00LogP0_exact hBridge19
theorem q11EdgeS001G020082P00LogP2_exact : (q11EdgeS001G020082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P00LogP2 := by
  have hBridge1 : q11EdgeS001G020082P00LogP2 = N3.frac (943676408067322344478508531339820979984108161) (31778756572426597323843307992490276635280770960001) := rfl
  have hBridge2 : q11EdgeS001G020082P00LogP1 = N3.frac (30719316529951025986881) (5637264990438767490301249) := rfl
  have hBridge3 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt4 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge8 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge10 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge9.trans hBridge8
  have hInt11 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31778756572426597323843307992490276635280770960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30719316529951025986881 : Int) * (30719316529951025986881 : Int) * (31778756572426597323843307992490276635280770960001 : Int) = (943676408067322344478508531339820979984108161 : Int) * 5637264990438767490301249 * 5637264990438767490301249 := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogP1 * (q11EdgeS001G020082P00LogY ^ 2)) = N3.frac (943676408067322344478508531339820979984108161) (31778756572426597323843307992490276635280770960001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31778756572426597323843307992490276635280770960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31778756572426597323843307992490276635280770960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (943676408067322344478508531339820979984108161 : Int) * 31778756572426597323843307992490276635280770960001 = (943676408067322344478508531339820979984108161 : Int) * 31778756572426597323843307992490276635280770960001 := rfl
  have hBridge19 : (q11EdgeS001G020082P00LogP1 * (q11EdgeS001G020082P00LogY ^ 2)) = q11EdgeS001G020082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 1 q11EdgeS001G020082P00LogP1 q11EdgeS001G020082P00LogP2 q11EdgeS001G020082P00LogP1_exact hBridge19
theorem q11EdgeS001G020082P00LogP3_exact : (q11EdgeS001G020082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P00LogP3 := by
  have hBridge1 : q11EdgeS001G020082P00LogP3 = N3.frac (28989094281267305028788221514599693363639223152194348180511671035841) (179145271865416341704707512347563004809855659171119820330476226138419341249) := rfl
  have hBridge2 : q11EdgeS001G020082P00LogP2 = N3.frac (943676408067322344478508531339820979984108161) (31778756572426597323843307992490276635280770960001) := rfl
  have hBridge3 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt4 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge8 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge10 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge9.trans hBridge8
  have hInt11 : (31778756572426597323843307992490276635280770960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179145271865416341704707512347563004809855659171119820330476226138419341249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (943676408067322344478508531339820979984108161 : Int) * (30719316529951025986881 : Int) * (179145271865416341704707512347563004809855659171119820330476226138419341249 : Int) = (28989094281267305028788221514599693363639223152194348180511671035841 : Int) * 31778756572426597323843307992490276635280770960001 * 5637264990438767490301249 := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogP2 * (q11EdgeS001G020082P00LogY ^ 2)) = N3.frac (28989094281267305028788221514599693363639223152194348180511671035841) (179145271865416341704707512347563004809855659171119820330476226138419341249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179145271865416341704707512347563004809855659171119820330476226138419341249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179145271865416341704707512347563004809855659171119820330476226138419341249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28989094281267305028788221514599693363639223152194348180511671035841 : Int) * 179145271865416341704707512347563004809855659171119820330476226138419341249 = (28989094281267305028788221514599693363639223152194348180511671035841 : Int) * 179145271865416341704707512347563004809855659171119820330476226138419341249 := rfl
  have hBridge19 : (q11EdgeS001G020082P00LogP2 * (q11EdgeS001G020082P00LogY ^ 2)) = q11EdgeS001G020082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 2 q11EdgeS001G020082P00LogP2 q11EdgeS001G020082P00LogP3 q11EdgeS001G020082P00LogP2_exact hBridge19
theorem q11EdgeS001G020082P00LogP4_exact : (q11EdgeS001G020082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P00LogP4 := by
  have hBridge1 : q11EdgeS001G020082P00LogP4 = N3.frac (890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921) (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001) := rfl
  have hBridge2 : q11EdgeS001G020082P00LogP3 = N3.frac (28989094281267305028788221514599693363639223152194348180511671035841) (179145271865416341704707512347563004809855659171119820330476226138419341249) := rfl
  have hBridge3 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt4 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge8 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge10 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge9.trans hBridge8
  have hInt11 : (179145271865416341704707512347563004809855659171119820330476226138419341249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28989094281267305028788221514599693363639223152194348180511671035841 : Int) * (30719316529951025986881 : Int) * (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 : Int) = (890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921 : Int) * 179145271865416341704707512347563004809855659171119820330476226138419341249 * 5637264990438767490301249 := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogP3 * (q11EdgeS001G020082P00LogY ^ 2)) = N3.frac (890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921) (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921 : Int) * 1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 = (890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921 : Int) * 1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 := rfl
  have hBridge19 : (q11EdgeS001G020082P00LogP3 * (q11EdgeS001G020082P00LogY ^ 2)) = q11EdgeS001G020082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 3 q11EdgeS001G020082P00LogP3 q11EdgeS001G020082P00LogP4 q11EdgeS001G020082P00LogP3_exact hBridge19
theorem q11EdgeS001G020082P00LogP5_exact : (q11EdgeS001G020082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P00LogP5 := by
  have hBridge1 : q11EdgeS001G020082P00LogP5 = N3.frac (27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401) (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249) := rfl
  have hBridge2 : q11EdgeS001G020082P00LogP4 = N3.frac (890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921) (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001) := rfl
  have hBridge3 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt4 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge8 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge10 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge9.trans hBridge8
  have hInt11 : (1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (890525163142843480435767426170318347645445005302738301281929065367802621394288110546801921 : Int) * (30719316529951025986881 : Int) * (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 : Int) = (27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401 : Int) * 1009889369289546656201548257605851282732886575023195484716855791162728945364012852085249883141920001 * 5637264990438767490301249 := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogP4 * (q11EdgeS001G020082P00LogY ^ 2)) = N3.frac (27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401) (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401 : Int) * 5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 = (27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401 : Int) * 5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 := rfl
  have hBridge19 : (q11EdgeS001G020082P00LogP4 * (q11EdgeS001G020082P00LogY ^ 2)) = q11EdgeS001G020082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 4 q11EdgeS001G020082P00LogP4 q11EdgeS001G020082P00LogP5 q11EdgeS001G020082P00LogP4_exact hBridge19
theorem q11EdgeS001G020082P00LogP6_exact : (q11EdgeS001G020082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P00LogP6 := by
  have hBridge1 : q11EdgeS001G020082P00LogP6 = N3.frac (840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281) (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001) := rfl
  have hBridge2 : q11EdgeS001G020082P00LogP5 = N3.frac (27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401) (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249) := rfl
  have hBridge3 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hInt4 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge8 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge10 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge9.trans hBridge8
  have hInt11 : (5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27356324364471285888730644666107590118420907295916351926383794397906984628609936227762473134413469330457451598401 : Int) * (30719316529951025986881 : Int) * (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 : Int) = (840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281 : Int) * 5693013985712249162021640008585519559034345998712762419970034736848114069316075308109923649136686687944867984666187748381249 * 5637264990438767490301249 := rfl
  have hBridge15 : (q11EdgeS001G020082P00LogP5 * (q11EdgeS001G020082P00LogY ^ 2)) = N3.frac (840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281) (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281 : Int) * 32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 = (840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281 : Int) * 32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 := rfl
  have hBridge19 : (q11EdgeS001G020082P00LogP5 * (q11EdgeS001G020082P00LogY ^ 2)) = q11EdgeS001G020082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00LogY ^ 2) 5 q11EdgeS001G020082P00LogP5 q11EdgeS001G020082P00LogP6 q11EdgeS001G020082P00LogP5_exact hBridge19
def q11EdgeS001G020082P00LogPositive : QI := ⟨((843436783939 : Rat) / 549755813888), ((210859195985 : Rat) / 137438953472)⟩
theorem q11EdgeS001G020082P00LogPositive_exact : logPos q11EdgeS001G020082P00LogArgument q11EdgeS001G020082P00LogK = q11EdgeS001G020082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P00LogArgument q11EdgeS001G020082P00LogK q11EdgeS001G020082P00LogDown q11EdgeS001G020082P00LogUp q11EdgeS001G020082P00LogY q11EdgeS001G020082P00LogH0 q11EdgeS001G020082P00LogP6 q11EdgeS001G020082P00LogPositive
    q11EdgeS001G020082P00LogDown_exact q11EdgeS001G020082P00LogUp_exact q11EdgeS001G020082P00LogY_exact q11EdgeS001G020082P00LogH0_exact q11EdgeS001G020082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P00LogDown = N3.frac (1274780896417) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082P00LogUp = N3.frac (637390448209) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G020082P00LogY = N3.frac (175269268641) (2374292524193) := rfl
  have hBridge7 : q11EdgeS001G020082P00LogH0 = N3.frac (2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588) (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865) := rfl
  have hBridge8 : q11EdgeS001G020082P00LogP6 = N3.frac (840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281) (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274780896417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274780896416 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2374292524193 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374292524192 rfl
  have hInt15 : (0 : Int) * 2374292524193 ≤ (175269268641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175269268641 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G020082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175269268641 : Int) * (2195804751900893921515844467717339024112926357980891161197702086928843765322486204490619584449764426981384066440542905165720588 : Int) * (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 : Int) = (384857092944102132138204513950323945470921266557602547276542482385817852555824794572882864511461547521765632646964507099377268362516480908 : Int) * 2374292524193 * 2191810384499215927378331403305425030228223209504413531688463373686523916686688993622320604917624374858774174096482283126780865 := rfl
  have hBridge21 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0) = N3.frac (384857092944102132138204513950323945470921266557602547276542482385817852555824794572882864511461547521765632646964507099377268362516480908) (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (384857092944102132138204513950323945470921266557602547276542482385817852555824794572882864511461547521765632646964507099377268362516480908 : Int) * (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 : Int) = (769714185888204264276409027900647890941842533115205094553084964771635705111649589145765729022923095043531265293929014198754536725032961816 : Int) * 1 * 5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) = N3.frac (769714185888204264276409027900647890941842533115205094553084964771635705111649589145765729022923095043531265293929014198754536725032961816) (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76198237484179273292846141067945931439265865400449362218048094018416727927588720266676872436869399075400011662362268559700350421287370364964500342913256198364193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175269268641 : Int) * (840367587248204768323725797316501729717136754499915770951984948137376089435041029512406311512116407526468975051074633487678601906577281 : Int) * (76198237484179273292846141067945931439265865400449362218048094018416727927588720266676872436869399075400011662362268559700350421287370364964500342913256198364193 : Int) = (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121 : Int) * 2374292524193 * 32093028431733931873982303040039116491165060804299826655571033366860535373435155094479793553709053804666810414495317742786589381911206579807112880001 := rfl
  have hBridge31 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) = N3.frac (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121) (76198237484179273292846141067945931439265865400449362218048094018416727927588720266676872436869399075400011662362268559700350421287370364964500342913256198364193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2374292524193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (175269268641 : Int) * (175269268641 : Int) * (5637264990438767490301249 : Int) = (30719316529951025986881 : Int) * 2374292524193 * 2374292524193 := rfl
  have hBridge36 : (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) = N3.frac (30719316529951025986881) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G020082P00LogY ^ 2) = (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogY) := pow_two q11EdgeS001G020082P00LogY
  have hBridge38 : (q11EdgeS001G020082P00LogY ^ 2) = N3.frac (30719316529951025986881) (5637264990438767490301249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5637264990438767490301249 - (30719316529951025986881 : Int) * 1) * (5637264990438767490301249 : Int) = (5606545673908816464314368 : Int) * 1 * 5637264990438767490301249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2)) = N3.frac (5606545673908816464314368) (5637264990438767490301249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76198237484179273292846141067945931439265865400449362218048094018416727927588720266676872436869399075400011662362268559700350421287370364964500342913256198364193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5637264990438767490301249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75783008152176788680505090403479447088213023411928880834711715900540962733935923091040078407980881259941946039824497105403704919461279653013595461924238944894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5606545673908816464314368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121 : Int) * 5637264990438767490301249 * (75783008152176788680505090403479447088213023411928880834711715900540962733935923091040078407980881259941946039824497105403704919461279653013595461924238944894976 : Int) = (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121 : Int) * 76198237484179273292846141067945931439265865400449362218048094018416727927588720266676872436869399075400011662362268559700350421287370364964500342913256198364193 * (5606545673908816464314368 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))) = N3.frac (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121) (75783008152176788680505090403479447088213023411928880834711715900540962733935923091040078407980881259941946039824497105403704919461279653013595461924238944894976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75783008152176788680505090403479447088213023411928880834711715900540962733935923091040078407980881259941946039824497105403704919461279653013595461924238944894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121 : Int) * (37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 : Int) = (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121 : Int) * 1 * 75783008152176788680505090403479447088213023411928880834711715900540962733935923091040078407980881259941946039824497105403704919461279653013595461924238944894976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2)))) = N3.frac (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121) (37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G020082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G020082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G020082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G020082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637390448209 : Int) * 1099511627776 - (1274780896417 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G020082P00LogUp - q11EdgeS001G020082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274780896417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274780896417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274780896417 : Int) = (1 : Int) * 1099511627776 * (1274780896417 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G020082P00LogUp - q11EdgeS001G020082P00LogDown) / q11EdgeS001G020082P00LogDown) = N3.frac (1) (1274780896417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (297718960597837384101984283727954970703694020546863460422081741037839496454748269286228879459924890664057645156453381485514555040740741493981982171845224426373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((769714185888204264276409027900647890941842533115205094553084964771635705111649589145765729022923095043531265293929014198754536725032961816 : Int) * 37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 - (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121 : Int) * 5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945) * (297718960597837384101984283727954970703694020546863460422081741037839496454748269286228879459924890664057645156453381485514555040740741493981982171845224426373120 : Int) = (44035078969771885620398228994545524071425051712971517417887280398922879281517199233747187974419937602911602234075204347565002269432509093776143785666204287534991 : Int) * 5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 * 37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) = N3.frac (44035078969771885620398228994545524071425051712971517417887280398922879281517199233747187974419937602911602234075204347565002269432509093776143785666204287534991) (297718960597837384101984283727954970703694020546863460422081741037839496454748269286228879459924890664057645156453381485514555040740741493981982171845224426373120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G020082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (297718960597837384101984283727954970703694020546863460422081741037839496454748269286228879459924890664057645156453381485514555040740741493981982171845224426373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (28392692622932184610556057331843850202912714056669565241058515647682141919588877609846961923592080179601444736142480991889434341501306676290701119598886912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((44035078969771885620398228994545524071425051712971517417887280398922879281517199233747187974419937602911602234075204347565002269432509093776143785666204287534991 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 297718960597837384101984283727954970703694020546863460422081741037839496454748269286228879459924890664057645156453381485514555040740741493981982171845224426373120) * (28392692622932184610556057331843850202912714056669565241058515647682141919588877609846961923592080179601444736142480991889434341501306676290701119598886912000000000000000000000 : Int) = (43560142063620448152605064107830067364059737416215771237479672360272227059495251394279718170879268154778389734104075445134316612320493936595024365002374020006559965717487909983 : Int) * 297718960597837384101984283727954970703694020546863460422081741037839496454748269286228879459924890664057645156453381485514555040740741493981982171845224426373120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) + ((q11EdgeS001G020082P00LogK : Rat) * L2.lo)) = N3.frac (43560142063620448152605064107830067364059737416215771237479672360272227059495251394279718170879268154778389734104075445134316612320493936595024365002374020006559965717487909983) (28392692622932184610556057331843850202912714056669565241058515647682141919588877609846961923592080179601444736142480991889434341501306676290701119598886912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((769714185888204264276409027900647890941842533115205094553084964771635705111649589145765729022923095043531265293929014198754536725032961816 : Int) * 37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 + (147290612406594607484308264023887858568134014765780602870856074187278222392040248120467151054761061557220525106378726632492555641031188248416345121 : Int) * 5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945) * (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 : Int) = (308245552788419401310152328368641942409017989655243116666835198658775949138780995240693440248232814606997239355297724690716717545957137837553519930370755810708247 : Int) * 5203999010365073264444447844446517498751291410963661872726707496807605486057903643791090467556181065816462581709295755126988232599221966945 * 37891504076088394340252545201739723544106511705964440417355857950270481366967961545520039203990440629970973019912248552701852459730639826506797730962119472447488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) = N3.frac (308245552788419401310152328368641942409017989655243116666835198658775949138780995240693440248232814606997239355297724690716717545957137837553519930370755810708247) (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274780896417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((308245552788419401310152328368641942409017989655243116666835198658775949138780995240693440248232814606997239355297724690716717545957137837553519930370755810708247 : Int) * 1274780896417 + (1 : Int) * 2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840) * (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 : Int) = (308245552790054217716675526883215317538667396768622116800163993984052352195753553135399826907882787051474031801128024508909112740285789817328825031029851072383767 : Int) * 2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 * 1274780896417 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) + ((q11EdgeS001G020082P00LogUp - q11EdgeS001G020082P00LogDown) / q11EdgeS001G020082P00LogDown)) = N3.frac (308245552790054217716675526883215317538667396768622116800163993984052352195753553135399826907882787051474031801128024508909112740285789817328825031029851072383767) (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G020082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (198748848360525292273892401322906951420388998396686956687409609533774993437122143268928733465144561257210113152997366943226040390509146734034907837192208384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((308245552790054217716675526883215317538667396768622116800163993984052352195753553135399826907882787051474031801128024508909112740285789817328825031029851072383767 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840) * (198748848360525292273892401322906951420388998396686956687409609533774993437122143268928733465144561257210113152997366943226040390509146734034907837192208384000000000000000000000 : Int) = (304920994445500590450542118883610517745939353963491789087544316503370765585961608285358118752447382309688888172435244896149843808373334026892425642100128676292656071973655255399 : Int) * 2084032724184861688713889986095684794925858143828044222954572187264876475183237885003602156219474234648403516095173670398601885285185190457873875202916570984611840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) + ((q11EdgeS001G020082P00LogUp - q11EdgeS001G020082P00LogDown) / q11EdgeS001G020082P00LogDown)) + ((q11EdgeS001G020082P00LogK : Rat) * L2.hi)) = N3.frac (304920994445500590450542118883610517745939353963491789087544316503370765585961608285358118752447382309688888172435244896149843808373334026892425642100128676292656071973655255399) (198748848360525292273892401322906951420388998396686956687409609533774993437122143268928733465144561257210113152997366943226040390509146734034907837192208384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (28392692622932184610556057331843850202912714056669565241058515647682141919588877609846961923592080179601444736142480991889434341501306676290701119598886912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686873567878 : Int) * 28392692622932184610556057331843850202912714056669565241058515647682141919588877609846961923592080179601444736142480991889434341501306676290701119598886912000000000000000000000 ≤ (43560142063620448152605064107830067364059737416215771237479672360272227059495251394279718170879268154778389734104075445134316612320493936595024365002374020006559965717487909983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16142324063745719168913938493111257623942451085044988573805527908260104818812975517403135603851090992790604323817749230335544796376786134237467358907725368189887655008490487808 rfl
  have hInt114 : (43560142063620448152605064107830067364059737416215771237479672360272227059495251394279718170879268154778389734104075445134316612320493936595024365002374020006559965717487909983 : Int) * 1099511627776 < ((1686873567878 : Int)+1) * 28392692622932184610556057331843850202912714056669565241058515647682141919588877609846961923592080179601444736142480991889434341501306676290701119598886912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12250368559186465441642118838732592578970262971624576667252987739422037100775902092443826319740989186810840412324731761553889545124520542053233760691161543810112344991509512191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) + ((q11EdgeS001G020082P00LogK : Rat) * L2.lo))) = N3.frac (1686873567878) 1099511627776 := root129_rdn_cert (1686873567878 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (198748848360525292273892401322906951420388998396686956687409609533774993437122143268928733465144561257210113152997366943226040390509146734034907837192208384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686873567880 : Int)-1) * 198748848360525292273892401322906951420388998396686956687409609533774993437122143268928733465144561257210113152997366943226040390509146734034907837192208384000000000000000000000 < (304920994445500590450542118883610517745939353963491789087544316503370765585961608285358118752447382309688888172435244896149843808373334026892425642100128676292656071973655255399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87369244764538452847719540389396939078157096103338252609254125403931118103776634071498772654118582655935311106628057032792713995254611533194665832257561114283902852411502362623 rfl
  have hInt118 : (304920994445500590450542118883610517745939353963491789087544316503370765585961608285358118752447382309688888172435244896149843808373334026892425642100128676292656071973655255399 : Int) * 1099511627776 ≤ (1686873567880 : Int) * 198748848360525292273892401322906951420388998396686956687409609533774993437122143268928733465144561257210113152997366943226040390509146734034907837192208384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111379603595986839426172860933510012342231902293348704078155484129843875333345509197429960811025978601274802046369309910433326395254535200840242004934647269716097147588497637376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) + ((q11EdgeS001G020082P00LogUp - q11EdgeS001G020082P00LogDown) / q11EdgeS001G020082P00LogDown)) + ((q11EdgeS001G020082P00LogK : Rat) * L2.hi))) = N3.frac (1686873567880) 1099511627776 := root129_rup_cert (1686873567880 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G020082P00LogPositive.lo = N3.frac (843436783939) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G020082P00LogPositive.hi = N3.frac (210859195985) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686873567878 : Int) * 549755813888 = (843436783939 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) + ((q11EdgeS001G020082P00LogK : Rat) * L2.lo))) = q11EdgeS001G020082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686873567880 : Int) * 137438953472 = (210859195985 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P00LogY * q11EdgeS001G020082P00LogP6) / ((1 : Rat) - (q11EdgeS001G020082P00LogY ^ 2))))) + ((q11EdgeS001G020082P00LogUp - q11EdgeS001G020082P00LogDown) / q11EdgeS001G020082P00LogDown)) + ((q11EdgeS001G020082P00LogK : Rat) * L2.hi))) = q11EdgeS001G020082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G020082P00LogValue : QI := ⟨((843436783939 : Rat) / 549755813888), ((210859195985 : Rat) / 137438953472)⟩
theorem q11EdgeS001G020082P00LogValue_exact : logI q11EdgeS001G020082P00LogArgument = q11EdgeS001G020082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P00LogArgument q11EdgeS001G020082P00LogK q11EdgeS001G020082P00LogPositive q11EdgeS001G020082P00LogValue q11EdgeS001G020082P00LogK_exact q11EdgeS001G020082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P00LogArgument = N3.frac (116441197784412003473873572898128676352564081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (116441197784412003473873572898128676352564081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116441197784412003473873572898128676352564080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P00LogPositive.lo = N3.frac (843436783939) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G020082P00LogPositive.hi = N3.frac (210859195985) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G020082P00LogValue.lo = N3.frac (843436783939) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G020082P00LogValue.hi = N3.frac (210859195985) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (843436783939 : Int) * 549755813888 = (843436783939 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G020082P00LogPositive.lo = q11EdgeS001G020082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210859195985 : Int) * 137438953472 = (210859195985 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G020082P00LogPositive.hi = q11EdgeS001G020082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P00AtanMagnitude : Rat := ((3592561730829682433997 : Rat) / 177231698950000000000)
def q11EdgeS001G020082P00AtanReduced : Rat := ((177231698950000000000 : Rat) / 3592561730829682433997)
def q11EdgeS001G020082P00AtanRatio : Rat := ((177231698950000000000 : Rat) / 3592561730829682433997)
def q11EdgeS001G020082P00AtanDown : Rat := ((13560540389 : Rat) / 274877906944)
def q11EdgeS001G020082P00AtanUp : Rat := ((54242161557 : Rat) / 1099511627776)
def q11EdgeS001G020082P00AtanIndex : Nat := 0
theorem q11EdgeS001G020082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P00AtanArgument = q11EdgeS001G020082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P00AtanArgument = N3.frac (3592561730829682433997) (177231698950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (0 : Int) * 177231698950000000000 ≤ (3592561730829682433997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592561730829682433997 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P00AtanMagnitude = N3.frac (3592561730829682433997) (177231698950000000000) := rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592561730829682433997 : Int) * 177231698950000000000 = (3592561730829682433997 : Int) * 177231698950000000000 := rfl
  have hBridge11 : q11EdgeS001G020082P00AtanArgument = q11EdgeS001G020082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P00AtanMagnitude = q11EdgeS001G020082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P00AtanMagnitude = N3.frac (3592561730829682433997) (177231698950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (1 : Int) * 177231698950000000000 < (3592561730829682433997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3415330031879682433996 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 177231698950000000000 * (3592561730829682433997 : Int) = (177231698950000000000 : Int) * 1 * (3592561730829682433997 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P00AtanMagnitude) = N3.frac (177231698950000000000) (3592561730829682433997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P00AtanReduced = N3.frac (177231698950000000000) (3592561730829682433997) := rfl
  have hInt14 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (177231698950000000000 : Int) * 3592561730829682433997 = (177231698950000000000 : Int) * 3592561730829682433997 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P00AtanMagnitude) = q11EdgeS001G020082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P00AtanIndex_exact : atIdx q11EdgeS001G020082P00AtanReduced = q11EdgeS001G020082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P00AtanReduced = N3.frac (177231698950000000000) (3592561730829682433997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3592561730829682433997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3592561730829682433996 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (177231698950000000000 : Int) * 8 < (1 : Int) * 3592561730829682433997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2174708139229682433996 rfl
  have hBridge13 : q11EdgeS001G020082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P00AtanIndex]
theorem q11EdgeS001G020082P00AtanRatio_exact : (q11EdgeS001G020082P00AtanReduced - (q11EdgeS001G020082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P00AtanReduced * ((q11EdgeS001G020082P00AtanIndex : Rat) / 4)) = q11EdgeS001G020082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P00AtanReduced = N3.frac (177231698950000000000) (3592561730829682433997) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((177231698950000000000 : Int) * 1 - (0 : Int) * 3592561730829682433997) * (3592561730829682433997 : Int) = (177231698950000000000 : Int) * 3592561730829682433997 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P00AtanReduced - ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (177231698950000000000) (3592561730829682433997) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177231698950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592561730829682433997 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P00AtanReduced * ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P00AtanReduced * ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (177231698950000000000 : Int) * 1 * (3592561730829682433997 : Int) = (177231698950000000000 : Int) * 3592561730829682433997 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P00AtanReduced - ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P00AtanReduced * ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (177231698950000000000) (3592561730829682433997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P00AtanRatio = N3.frac (177231698950000000000) (3592561730829682433997) := rfl
  have hInt35 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3592561730829682433997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (177231698950000000000 : Int) * 3592561730829682433997 = (177231698950000000000 : Int) * 3592561730829682433997 := rfl
  have hBridge38 : ((q11EdgeS001G020082P00AtanReduced - ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P00AtanReduced * ((q11EdgeS001G020082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P00AtanDown_exact : rdn q11EdgeS001G020082P00AtanRatio = q11EdgeS001G020082P00AtanDown := by
  have hBridge1 : q11EdgeS001G020082P00AtanRatio = N3.frac (177231698950000000000) (3592561730829682433997) := rfl
  have hInt2 : 0 < (3592561730829682433997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54242161556 : Int) * 3592561730829682433997 ≤ (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2453869530159419180668 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 < ((54242161556 : Int)+1) * 3592561730829682433997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1138692200670263253328 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P00AtanRatio) = N3.frac (54242161556) 1099511627776 := root129_rdn_cert (54242161556 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54242161556 : Int) * 274877906944 = (13560540389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P00AtanRatio) = q11EdgeS001G020082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P00AtanUp_exact : rup q11EdgeS001G020082P00AtanRatio = q11EdgeS001G020082P00AtanUp := by
  have hBridge1 : q11EdgeS001G020082P00AtanRatio = N3.frac (177231698950000000000) (3592561730829682433997) := rfl
  have hInt2 : 0 < (3592561730829682433997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54242161557 : Int)-1) * 3592561730829682433997 < (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2453869530159419180667 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 ≤ (54242161557 : Int) * 3592561730829682433997 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1138692200670263253329 rfl
  have hBridge5 : (rup q11EdgeS001G020082P00AtanRatio) = N3.frac (54242161557) 1099511627776 := root129_rup_cert (54242161557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P00AtanUp = N3.frac (54242161557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54242161557 : Int) * 1099511627776 = (54242161557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P00AtanRatio) = q11EdgeS001G020082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P00AtanH0 : Rat := ((775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383 : Rat) / (315 * 2 ^ 380))
def q11EdgeS001G020082P00AtanH1 : Rat := ((3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617 : Rat) / (315 * 2 ^ 304))
def q11EdgeS001G020082P00AtanH2 : Rat := ((27128473750809114375002292929364603333733693939745426503416183935080103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS001G020082P00AtanH3 : Rat := ((51283851178191050804091174019120881176550574925 : Rat) / (63 * 2 ^ 152))
def q11EdgeS001G020082P00AtanH4 : Rat := ((75407409698571114106237 : Rat) / (9 * 2 ^ 76))
def q11EdgeS001G020082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P00AtanP1 : Rat := ((183888255641700271321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G020082P00AtanP2 : Rat := ((33814890562947311664269707923445015085041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G020082P00AtanP3 : Rat := ((6218161240335373247816914763791397048232955770550747588409161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G020082P00AtanP4 : Rat := ((1143446823784103156355669917555256362069779182635483604554226191385600048461971681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G020082P00AtanP5 : Rat := ((210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G020082P00AtanP6 : Rat := ((38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G020082P00AtanH6_exact : hsum (-q11EdgeS001G020082P00AtanDown ^ 2) 6 0 = q11EdgeS001G020082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge8 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (-183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P00AtanH5_exact : hsum (-q11EdgeS001G020082P00AtanDown ^ 2) 5 1 = q11EdgeS001G020082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge8 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (-183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-183888255641700271321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH6)) = q11EdgeS001G020082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P00AtanDown ^ 2) 5 0 q11EdgeS001G020082P00AtanH6 q11EdgeS001G020082P00AtanH5 q11EdgeS001G020082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_40562cfbfa4633c0 : q11EdgeS001G020082P00AtanH4 = N3.frac (75407409698571114106237) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanH4_exact : hsum (-q11EdgeS001G020082P00AtanDown ^ 2) 4 2 = q11EdgeS001G020082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge8 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (-183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P00AtanH4 = N3.frac (75407409698571114106237) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40562cfbfa4633c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-183888255641700271321 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-16717114149245479211 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH5) = N3.frac (-16717114149245479211) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-16717114149245479211 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75407409698571114106237 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH5)) = N3.frac (75407409698571114106237) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75407409698571114106237 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75407409698571114106237 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH5)) = q11EdgeS001G020082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P00AtanDown ^ 2) 4 1 q11EdgeS001G020082P00AtanH5 q11EdgeS001G020082P00AtanH4 q11EdgeS001G020082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21911390f2a46640 : q11EdgeS001G020082P00AtanH3 = N3.frac (51283851178191050804091174019120881176550574925) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanH3_exact : hsum (-q11EdgeS001G020082P00AtanDown ^ 2) 3 3 = q11EdgeS001G020082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge8 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (-183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P00AtanH3 = N3.frac (51283851178191050804091174019120881176550574925) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21911390f2a46640
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P00AtanH4 = N3.frac (75407409698571114106237) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40562cfbfa4633c0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-183888255641700271321 : Int) * (75407409698571114106237 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-13866537031929273429588697294420533318329077 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH4) = N3.frac (-13866537031929273429588697294420533318329077) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-13866537031929273429588697294420533318329077 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51283851178191050804091174019120881176550574925 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH4)) = N3.frac (51283851178191050804091174019120881176550574925) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51283851178191050804091174019120881176550574925 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51283851178191050804091174019120881176550574925 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH4)) = q11EdgeS001G020082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P00AtanDown ^ 2) 3 2 q11EdgeS001G020082P00AtanH4 q11EdgeS001G020082P00AtanH3 q11EdgeS001G020082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e75c9dd2f6c44954 : q11EdgeS001G020082P00AtanH2 = N3.frac (27128473750809114375002292929364603333733693939745426503416183935080103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanH2_exact : hsum (-q11EdgeS001G020082P00AtanDown ^ 2) 2 4 = q11EdgeS001G020082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge8 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (-183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P00AtanH2 = N3.frac (27128473750809114375002292929364603333733693939745426503416183935080103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e75c9dd2f6c44954
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P00AtanH3 = N3.frac (51283851178191050804091174019120881176550574925) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21911390f2a46640
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-183888255641700271321 : Int) * (51283851178191050804091174019120881176550574925 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-9430497935746107604411655670236877058509527635094111507251039225925 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH3) = N3.frac (-9430497935746107604411655670236877058509527635094111507251039225925) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-9430497935746107604411655670236877058509527635094111507251039225925 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27128473750809114375002292929364603333733693939745426503416183935080103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH3)) = N3.frac (27128473750809114375002292929364603333733693939745426503416183935080103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27128473750809114375002292929364603333733693939745426503416183935080103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27128473750809114375002292929364603333733693939745426503416183935080103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH3)) = q11EdgeS001G020082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P00AtanDown ^ 2) 2 3 q11EdgeS001G020082P00AtanH3 q11EdgeS001G020082P00AtanH2 q11EdgeS001G020082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_797f19f2ba375a3c : q11EdgeS001G020082P00AtanH1 = N3.frac (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanH1_exact : hsum (-q11EdgeS001G020082P00AtanDown ^ 2) 1 5 = q11EdgeS001G020082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge8 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (-183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P00AtanH1 = N3.frac (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_797f19f2ba375a3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P00AtanH2 = N3.frac (27128473750809114375002292929364603333733693939745426503416183935080103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e75c9dd2f6c44954
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-183888255641700271321 : Int) * (27128473750809114375002292929364603333733693939745426503416183935080103 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-4988607716257941846933422505498387878577857460674314137038167215491942990413608544968626063 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH2) = N3.frac (-4988607716257941846933422505498387878577857460674314137038167215491942990413608544968626063) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-4988607716257941846933422505498387878577857460674314137038167215491942990413608544968626063 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH2)) = N3.frac (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH2)) = q11EdgeS001G020082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P00AtanDown ^ 2) 1 4 q11EdgeS001G020082P00AtanH2 q11EdgeS001G020082P00AtanH1 q11EdgeS001G020082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ebd8adbbea5d88c2 : q11EdgeS001G020082P00AtanH0 = N3.frac (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanH0_exact : hsum (-q11EdgeS001G020082P00AtanDown ^ 2) 0 6 = q11EdgeS001G020082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge8 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (-183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P00AtanH0 = N3.frac (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ebd8adbbea5d88c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P00AtanH1 = N3.frac (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_797f19f2ba375a3c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-183888255641700271321 : Int) * (3417231832525678683084055334022256922687889043898098586931677787699868640611992057843138965617 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-628388800806437889821510997331499237565805375457628667038985175312453649308116094787408631114054528629736190170057 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH1) = N3.frac (-628388800806437889821510997331499237565805375457628667038985175312453649308116094787408631114054528629736190170057) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-628388800806437889821510997331499237565805375457628667038985175312453649308116094787408631114054528629736190170057 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH1)) = N3.frac (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P00AtanDown ^ 2)) * q11EdgeS001G020082P00AtanH1)) = q11EdgeS001G020082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P00AtanDown ^ 2) 0 5 q11EdgeS001G020082P00AtanH1 q11EdgeS001G020082P00AtanH0 q11EdgeS001G020082P00AtanH1_exact hBridge33
theorem q11EdgeS001G020082P00AtanP0_exact : (q11EdgeS001G020082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a78933857e45fcd1 : q11EdgeS001G020082P00AtanP1 = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanP1_exact : (q11EdgeS001G020082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P00AtanP1 = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a78933857e45fcd1
  have hBridge2 : q11EdgeS001G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge10 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (183888255641700271321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00AtanP0 * (q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183888255641700271321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (183888255641700271321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P00AtanP0 * (q11EdgeS001G020082P00AtanDown ^ 2)) = q11EdgeS001G020082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00AtanDown ^ 2) 0 q11EdgeS001G020082P00AtanP0 q11EdgeS001G020082P00AtanP1 q11EdgeS001G020082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21b1773d69a84436 : q11EdgeS001G020082P00AtanP2 = N3.frac (33814890562947311664269707923445015085041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanP2_exact : (q11EdgeS001G020082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P00AtanP2 = N3.frac (33814890562947311664269707923445015085041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21b1773d69a84436
  have hBridge2 : q11EdgeS001G020082P00AtanP1 = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a78933857e45fcd1
  have hBridge3 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge10 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183888255641700271321 : Int) * (183888255641700271321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (33814890562947311664269707923445015085041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00AtanP1 * (q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (33814890562947311664269707923445015085041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33814890562947311664269707923445015085041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (33814890562947311664269707923445015085041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P00AtanP1 * (q11EdgeS001G020082P00AtanDown ^ 2)) = q11EdgeS001G020082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00AtanDown ^ 2) 1 q11EdgeS001G020082P00AtanP1 q11EdgeS001G020082P00AtanP2 q11EdgeS001G020082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5905050af82336be : q11EdgeS001G020082P00AtanP3 = N3.frac (6218161240335373247816914763791397048232955770550747588409161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanP3_exact : (q11EdgeS001G020082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P00AtanP3 = N3.frac (6218161240335373247816914763791397048232955770550747588409161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5905050af82336be
  have hBridge2 : q11EdgeS001G020082P00AtanP2 = N3.frac (33814890562947311664269707923445015085041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21b1773d69a84436
  have hBridge3 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge10 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33814890562947311664269707923445015085041 : Int) * (183888255641700271321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (6218161240335373247816914763791397048232955770550747588409161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00AtanP2 * (q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (6218161240335373247816914763791397048232955770550747588409161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6218161240335373247816914763791397048232955770550747588409161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (6218161240335373247816914763791397048232955770550747588409161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P00AtanP2 * (q11EdgeS001G020082P00AtanDown ^ 2)) = q11EdgeS001G020082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00AtanDown ^ 2) 2 q11EdgeS001G020082P00AtanP2 q11EdgeS001G020082P00AtanP3 q11EdgeS001G020082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab7227134db34cb0 : q11EdgeS001G020082P00AtanP4 = N3.frac (1143446823784103156355669917555256362069779182635483604554226191385600048461971681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanP4_exact : (q11EdgeS001G020082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P00AtanP4 = N3.frac (1143446823784103156355669917555256362069779182635483604554226191385600048461971681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ab7227134db34cb0
  have hBridge2 : q11EdgeS001G020082P00AtanP3 = N3.frac (6218161240335373247816914763791397048232955770550747588409161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5905050af82336be
  have hBridge3 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge10 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6218161240335373247816914763791397048232955770550747588409161 : Int) * (183888255641700271321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1143446823784103156355669917555256362069779182635483604554226191385600048461971681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00AtanP3 * (q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (1143446823784103156355669917555256362069779182635483604554226191385600048461971681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1143446823784103156355669917555256362069779182635483604554226191385600048461971681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1143446823784103156355669917555256362069779182635483604554226191385600048461971681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P00AtanP3 * (q11EdgeS001G020082P00AtanDown ^ 2)) = q11EdgeS001G020082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00AtanDown ^ 2) 3 q11EdgeS001G020082P00AtanP3 q11EdgeS001G020082P00AtanP4 q11EdgeS001G020082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0941e43f4b4e04d4 : q11EdgeS001G020082P00AtanP5 = N3.frac (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanP5_exact : (q11EdgeS001G020082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P00AtanP5 = N3.frac (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0941e43f4b4e04d4
  have hBridge2 : q11EdgeS001G020082P00AtanP4 = N3.frac (1143446823784103156355669917555256362069779182635483604554226191385600048461971681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ab7227134db34cb0
  have hBridge3 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge10 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1143446823784103156355669917555256362069779182635483604554226191385600048461971681 : Int) * (183888255641700271321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00AtanP4 * (q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P00AtanP4 * (q11EdgeS001G020082P00AtanDown ^ 2)) = q11EdgeS001G020082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00AtanDown ^ 2) 4 q11EdgeS001G020082P00AtanP4 q11EdgeS001G020082P00AtanP5 q11EdgeS001G020082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45552ebd5db94931 : q11EdgeS001G020082P00AtanP6 = N3.frac (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanP6_exact : (q11EdgeS001G020082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P00AtanP6 = N3.frac (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_45552ebd5db94931
  have hBridge2 : q11EdgeS001G020082P00AtanP5 = N3.frac (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0941e43f4b4e04d4
  have hBridge3 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13560540389 : Int) * (13560540389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183888255641700271321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P00AtanDown ^ 2) = (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanDown) := pow_two q11EdgeS001G020082P00AtanDown
  have hBridge10 : (q11EdgeS001G020082P00AtanDown ^ 2) = N3.frac (183888255641700271321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210266441844701363225630971855315830170585590680054095754334148093688043308931430308944631448318460601 : Int) * (183888255641700271321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P00AtanP5 * (q11EdgeS001G020082P00AtanDown ^ 2)) = N3.frac (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P00AtanP5 * (q11EdgeS001G020082P00AtanDown ^ 2)) = q11EdgeS001G020082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P00AtanDown ^ 2) 5 q11EdgeS001G020082P00AtanP5 q11EdgeS001G020082P00AtanP6 q11EdgeS001G020082P00AtanP5_exact hBridge19
def q11EdgeS001G020082P00AtanSeries : QI := ⟨((10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Rat) / (4095 * 2 ^ 494)), ((10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS001G020082P00AtanShifted : QI := ⟨((10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Rat) / (4095 * 2 ^ 494)), ((10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS001G020082P00AtanPositive : QI := ⟨((6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733 : Rat) / (78105926513671875 * 2 ^ 494)), ((6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS001G020082P00AtanValue : QI := ⟨((209113825533 : Rat) / 137438953472), ((836455302133 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5ac427104c807728 : q11EdgeS001G020082P00AtanSeries.lo = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4d25a9d9488a0b6 : q11EdgeS001G020082P00AtanSeries.hi = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanSeries_exact : atser q11EdgeS001G020082P00AtanRatio = q11EdgeS001G020082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P00AtanRatio q11EdgeS001G020082P00AtanDown q11EdgeS001G020082P00AtanUp q11EdgeS001G020082P00AtanH0 q11EdgeS001G020082P00AtanP6 q11EdgeS001G020082P00AtanSeries
    q11EdgeS001G020082P00AtanDown_exact q11EdgeS001G020082P00AtanUp_exact q11EdgeS001G020082P00AtanH0_exact q11EdgeS001G020082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P00AtanDown = N3.frac (13560540389) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G020082P00AtanUp = N3.frac (54242161557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P00AtanH0 = N3.frac (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ebd8adbbea5d88c2
  have hBridge7 : q11EdgeS001G020082P00AtanP6 = N3.frac (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_45552ebd5db94931
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13560540389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13560540389 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (13560540389 : Int) * (775098608190709871601922090974245897549941561511830852608193041220775193727043217817430958261932722149750752368995383 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (10510755981827807428438868644687593852543538689470910178129707727783063880424868996761796937729911919912409983782899322526023987 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanH0) = N3.frac (10510755981827807428438868644687593852543538689470910178129707727783063880424868996761796937729911919912409983782899322526023987) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13560540389 : Int) * (38665529210809147461128583216534106864922419574910542226711177328373407791858838953040836620483777257756446611874748723921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (524325470525236739517290960230158288737822637997178618927206914799148712035069091009356739358420526223085957805449737079956930945269 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanP6) = N3.frac (524325470525236739517290960230158288737822637997178618927206914799148712035069091009356739358420526223085957805449737079956930945269) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (524325470525236739517290960230158288737822637997178618927206914799148712035069091009356739358420526223085957805449737079956930945269 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (524325470525236739517290960230158288737822637997178618927206914799148712035069091009356739358420526223085957805449737079956930945269 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanP6) / (13 : Rat)) = N3.frac (524325470525236739517290960230158288737822637997178618927206914799148712035069091009356739358420526223085957805449737079956930945269) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((10510755981827807428438868644687593852543538689470910178129707727783063880424868996761796937729911919912409983782899322526023987 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (524325470525236739517290960230158288737822637997178618927206914799148712035069091009356739358420526223085957805449737079956930945269 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanH0) - ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanP6) / (13 : Rat))) = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((10510755981827807428438868644687593852543538689470910178129707727783063880424868996761796937729911919912409983782899322526023987 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (524325470525236739517290960230158288737822637997178618927206914799148712035069091009356739358420526223085957805449737079956930945269 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10324213485706695810889487212999862825844488665307507096858252744459530206923352112199325053098604279807538853418724410904819206663710690251167328357751 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanH0) + ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanP6) / (13 : Rat))) = N3.frac (10324213485706695810889487212999862825844488665307507096858252744459530206923352112199325053098604279807538853418724410904819206663710690251167328357751) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54242161557 : Int) * 274877906944 - (13560540389 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G020082P00AtanUp - q11EdgeS001G020082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((10324213485706695810889487212999862825844488665307507096858252744459530206923352112199325053098604279807538853418724410904819206663710690251167328357751 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanH0) + ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P00AtanUp - q11EdgeS001G020082P00AtanDown)) = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P00AtanSeries.lo = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ac427104c807728
  have hBridge52 : q11EdgeS001G020082P00AtanSeries.hi = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4d25a9d9488a0b6
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanH0) - ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanP6) / (13 : Rat))) = q11EdgeS001G020082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanH0) + ((q11EdgeS001G020082P00AtanDown * q11EdgeS001G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P00AtanUp - q11EdgeS001G020082P00AtanDown)) = q11EdgeS001G020082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_229fd6ae64fe5b39 : q11EdgeS001G020082P00AtanShifted.lo = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b9bf5c1af370728 : q11EdgeS001G020082P00AtanShifted.hi = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanShifted_exact : atanS q11EdgeS001G020082P00AtanReduced = q11EdgeS001G020082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P00AtanReduced q11EdgeS001G020082P00AtanRatio q11EdgeS001G020082P00AtanIndex q11EdgeS001G020082P00AtanSeries q11EdgeS001G020082P00AtanShifted
    q11EdgeS001G020082P00AtanIndex_exact q11EdgeS001G020082P00AtanRatio_exact q11EdgeS001G020082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P00AtanSeries.lo = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ac427104c807728
  have hBridge5 : q11EdgeS001G020082P00AtanSeries.hi = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4d25a9d9488a0b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P00AtanSeries.lo) = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P00AtanSeries.hi) = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P00AtanShifted.lo = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_229fd6ae64fe5b39
  have hBridge17 : q11EdgeS001G020082P00AtanShifted.hi = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b9bf5c1af370728
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P00AtanSeries.lo) = q11EdgeS001G020082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P00AtanSeries.hi) = q11EdgeS001G020082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5e8bc3112bb35476 : q11EdgeS001G020082P00AtanPositive.lo = N3.frac (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f95b31474f0138dd : q11EdgeS001G020082P00AtanPositive.hi = N3.frac (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P00AtanPositive_exact : atanP q11EdgeS001G020082P00AtanMagnitude = q11EdgeS001G020082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P00AtanMagnitude q11EdgeS001G020082P00AtanReduced q11EdgeS001G020082P00AtanShifted q11EdgeS001G020082P00AtanPositive
    q11EdgeS001G020082P00AtanReduced_exact q11EdgeS001G020082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P00AtanMagnitude = N3.frac (3592561730829682433997) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (1 : Int) * 177231698950000000000 < (3592561730829682433997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3415330031879682433996 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P00AtanShifted.lo = N3.frac (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_229fd6ae64fe5b39
  have hBridge24 : q11EdgeS001G020082P00AtanShifted.hi = N3.frac (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b9bf5c1af370728
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (10324213485897185703752879866875029609415776893670909424667185061698103158324614056828084380843932430378602008680889052567389446576531438645994657402231 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P00AtanShifted.hi) = N3.frac (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (10324213485706695480564440782100716929951183720307785192029990806237000282782995788735636471005076943912793057613792890360665789230376329878300832838281 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P00AtanShifted.lo) = N3.frac (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P00AtanPositive.lo = N3.frac (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e8bc3112bb35476
  have hBridge46 : q11EdgeS001G020082P00AtanPositive.hi = N3.frac (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f95b31474f0138dd
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P00AtanShifted.hi) = q11EdgeS001G020082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P00AtanShifted.lo) = q11EdgeS001G020082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P00AtanValue_exact : atanI q11EdgeS001G020082P00AtanArgument = q11EdgeS001G020082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P00AtanArgument q11EdgeS001G020082P00AtanMagnitude q11EdgeS001G020082P00AtanPositive q11EdgeS001G020082P00AtanValue
    q11EdgeS001G020082P00AtanMagnitude_exact q11EdgeS001G020082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P00AtanArgument = N3.frac (3592561730829682433997) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (0 : Int) * 177231698950000000000 ≤ (3592561730829682433997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592561730829682433997 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P00AtanPositive.lo = N3.frac (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e8bc3112bb35476
  have hBridge10 : q11EdgeS001G020082P00AtanPositive.hi = N3.frac (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f95b31474f0138dd
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1672910604264 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 900857900902222821764590037348431231063367538737620253768688133450600338093112516480797755908358844515991903182464738343681521023609890299872347150125907117822967808 rfl
  have hInt13 : (6078196750189319268256091498580140518173998626962979960005720230213368668295754308865262380320504174554354289603969862544938921500537688658027689049866492570390733733 : Int) * 1099511627776 < ((1672910604264 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3094004697080273486831547667652511275824291646953960015846389288319992558927806300516906460355703537327599122736960299392837060353479337303020862449874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P00AtanPositive.lo) = N3.frac (1672910604264) 1099511627776 := root129_rdn_cert (1672910604264 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1672910604266 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 900864850282529937540620225095046698285111417092813270571579240869759427554576370887318099173208296552417199460861198824665877568835918462316323122384224189788717055 rfl
  have hInt17 : (6078196750192952580943691984299055240459941068825141430517399932686723703958206875465014390937483911432346063688736680233551477638476700534326512436258431323151293531 : Int) * 1099511627776 ≤ (1672910604266 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3093997747699966371055517479905895808602547768598766999043498180900833469466342446110386117090854085291173826458563838911852703808253309140576886477615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS001G020082P00AtanPositive.hi) = N3.frac (1672910604266) 1099511627776 := root129_rup_cert (1672910604266 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P00AtanValue.lo = N3.frac (209113825533) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G020082P00AtanValue.hi = N3.frac (836455302133) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672910604264 : Int) * 137438953472 = (209113825533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P00AtanPositive.lo) = q11EdgeS001G020082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672910604266 : Int) * 549755813888 = (836455302133 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P00AtanPositive.hi) = q11EdgeS001G020082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P00 : EV := ⟨⟨((-373278227971 : Rat) / 1099511627776), ((-729059039 : Rat) / 2147483648)⟩, ⟨((843436783939 : Rat) / 1099511627776), ((210859195985 : Rat) / 274877906944)⟩, ⟨((209113825533 : Rat) / 137438953472), ((836455302133 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G020082P00AtU_exact : edge q11EdgeS001G020082P00U q11EdgeS001G020082Y = q11EdgeS001G020082P00 := by
  refine q11Edge082_exact q11EdgeS001G020082P00U q11EdgeS001G020082Y q11EdgeS001G020082P00LogArgument q11EdgeS001G020082P00AtanArgument q11EdgeS001G020082P00LogValue q11EdgeS001G020082P00AtanValue q11EdgeS001G020082P00
    q11EdgeS001G020082P00LogArgument_exact q11EdgeS001G020082P00AtanArgument_exact q11EdgeS001G020082P00LogValue_exact q11EdgeS001G020082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P00U = N3.frac (10777685192489047301991) (5010781627963400045000) := rfl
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
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (10777685192489047301991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10777685192489047301991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P00LogValue.lo = N3.frac (843436783939) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G020082P00LogValue.hi = N3.frac (210859195985) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (843436783939 : Int) * (1099511627776 : Int) = (843436783939 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.lo) = N3.frac (843436783939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (210859195985 : Int) * (274877906944 : Int) = (210859195985 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.hi) = N3.frac (210859195985) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P00AtanValue.lo = N3.frac (209113825533) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G020082P00AtanValue.hi = N3.frac (836455302133) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((843436783939 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256074843837 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.lo) - (1 : Rat)) = N3.frac (-256074843837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10777685192489047301991 : Int) * (-256074843837 : Int) * (5509412664192113223229421649920000 : Int) = (-2759894052590980073190251504179467 : Int) * 5010781627963400045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2759894052590980073190251504179467) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076057160975022113911996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (209113825533 : Int) * (1076057160975022113911996416 : Int) = (173726243311628809173515625 : Int) * 1002156325592680009 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.lo) = N3.frac (173726243311628809173515625) (1076057160975022113911996416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076057160975022113911996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2759894052590980073190251504179467 : Int) * 1076057160975022113911996416 + (173726243311628809173515625 : Int) * 5509412664192113223229421649920000) * (5509412664192113223229421649920000 : Int) = (-1870415686835440570221851504179467 : Int) * 5509412664192113223229421649920000 * 1076057160975022113911996416 := rfl
  have hBridge57 : ((q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.lo)) = N3.frac (-1870415686835440570221851504179467) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((210859195985 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64018710959 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.hi) - (1 : Rat)) = N3.frac (-64018710959) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377353166048028305807355412480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10777685192489047301991 : Int) * (-64018710959 : Int) * (1377353166048028305807355412480000 : Int) = (-689973513145050596999440614219369 : Int) * 5010781627963400045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.hi) - (1 : Rat))) = N3.frac (-689973513145050596999440614219369) (1377353166048028305807355412480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (836455302133 : Int) * (4304228643900088455647985664 : Int) = (694904973247346010282890625 : Int) * 1002156325592680009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.hi) = N3.frac (694904973247346010282890625) (4304228643900088455647985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377353166048028305807355412480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377353166048028305807355412480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-689973513145050596999440614219369 : Int) * 4304228643900088455647985664 + (694904973247346010282890625 : Int) * 1377353166048028305807355412480000) * (1377353166048028305807355412480000 : Int) = (-467603921705899873708915614219369 : Int) * 1377353166048028305807355412480000 * 4304228643900088455647985664 := rfl
  have hBridge77 : ((q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.hi)) = N3.frac (-467603921705899873708915614219369) (1377353166048028305807355412480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5509412664192113223229421649920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-373278227971 : Int) * 5509412664192113223229421649920000 ≤ (-1870415686835440570221851504179467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417792670138086668400885506244608 rfl
  have hInt80 : (-1870415686835440570221851504179467 : Int) * 1099511627776 < ((-373278227971 : Int)+1) * 5509412664192113223229421649920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5091619994054026554828536143675391 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.lo))) = N3.frac (-373278227971) 1099511627776 := root129_rdn_cert (-373278227971 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377353166048028305807355412480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-373278227968 : Int)-1) * 1377353166048028305807355412480000 < (-467603921705899873708915614219369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604591853560226862554206915526655 rfl
  have hInt84 : (-467603921705899873708915614219369 : Int) * 1099511627776 ≤ (-373278227968 : Int) * 1377353166048028305807355412480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772761312487801443253148496953344 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.hi))) = N3.frac (-373278227968) 1099511627776 := root129_rup_cert (-373278227968 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P00.g.lo = N3.frac (-373278227971) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-373278227971 : Int) * 1099511627776 = (-373278227971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.lo))) = q11EdgeS001G020082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P00.g.hi = N3.frac (-729059039) (2147483648) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-373278227968 : Int) * 2147483648 = (-729059039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P00AtanValue.hi))) = q11EdgeS001G020082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P00.l.lo = N3.frac (843436783939) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843436783939 : Int) * 1099511627776 = (843436783939 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.lo) = q11EdgeS001G020082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P00.l.hi = N3.frac (210859195985) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (210859195985 : Int) * 274877906944 = (210859195985 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P00LogValue.hi) = q11EdgeS001G020082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P00.a.lo = N3.frac (209113825533) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209113825533 : Int) * 137438953472 = (209113825533 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G020082P00AtanValue.lo = q11EdgeS001G020082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P00.a.hi = N3.frac (836455302133) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836455302133 : Int) * 549755813888 = (836455302133 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G020082P00AtanValue.hi = q11EdgeS001G020082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P00_exact : edge (q11EdgeS001G020082X - pinnedEdge 0) q11EdgeS001G020082Y = q11EdgeS001G020082P00 := by
  rw [q11EdgeS001G020082P00U_exact]
  exact q11EdgeS001G020082P00AtU_exact

end Li2Lean.P0.Q11Data
end
