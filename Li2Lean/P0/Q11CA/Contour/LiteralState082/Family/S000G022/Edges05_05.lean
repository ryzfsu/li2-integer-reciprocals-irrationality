/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G022.Coordinates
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
def q11EdgeS000G022082P05U : Rat := ((3827736551558805878933 : Rat) / 2500744682443615022500)
def q11EdgeS000G022082P05LogArgument : Rat := ((14661330081145702825453938970496082653218489 : Rat) / 6253723966770016940941164978187675506250000)
def q11EdgeS000G022082P05AtanArgument : Rat := ((3827736551558805878933 : Rat) / 98807757825000000000)
theorem q11EdgeS000G022082P05U_exact : q11EdgeS000G022082X - pinnedEdge 5 = q11EdgeS000G022082P05U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (28 : Int) * 5001489364887230045000) * (2500744682443615022500 : Int) = (3827736551558805878933 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 5) = N3.frac (3827736551558805878933) (2500744682443615022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P05U = N3.frac (3827736551558805878933) (2500744682443615022500) := rfl
  have hInt9 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3827736551558805878933 : Int) * 2500744682443615022500 = (3827736551558805878933 : Int) * 2500744682443615022500 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 5) = q11EdgeS000G022082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P05LogArgument_exact : q11EdgeS000G022082P05U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P05LogArgument := by
  have hBridge1 : q11EdgeS000G022082P05U = N3.frac (3827736551558805878933) (2500744682443615022500) := rfl
  have hInt2 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3827736551558805878933 : Int) * (3827736551558805878933 : Int) * (6253723966770016940941164978187675506250000 : Int) = (14651567108139298976723313970496082653218489 : Int) * 2500744682443615022500 * 2500744682443615022500 := rfl
  have hBridge6 : (q11EdgeS000G022082P05U * q11EdgeS000G022082P05U) = N3.frac (14651567108139298976723313970496082653218489) (6253723966770016940941164978187675506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05U ^ 2) = (q11EdgeS000G022082P05U * q11EdgeS000G022082P05U) := pow_two q11EdgeS000G022082P05U
  have hBridge8 : (q11EdgeS000G022082P05U ^ 2) = N3.frac (14651567108139298976723313970496082653218489) (6253723966770016940941164978187675506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt10 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39523103130000000 : Int) * (39523103130000000 : Int) * (1000595834683202710550586396510028081 : Int) = (1562075681024615796900000000000000 : Int) * 1000297872977446009 * 1000297872977446009 := rfl
  have hBridge14 : (q11EdgeS000G022082Y * q11EdgeS000G022082Y) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G022082Y ^ 2) = (q11EdgeS000G022082Y * q11EdgeS000G022082Y) := pow_two q11EdgeS000G022082Y
  have hBridge16 : (q11EdgeS000G022082Y ^ 2) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := hBridge15.trans hBridge14
  have hInt17 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14651567108139298976723313970496082653218489 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 6253723966770016940941164978187675506250000) * (6253723966770016940941164978187675506250000 : Int) = (14661330081145702825453938970496082653218489 : Int) * 6253723966770016940941164978187675506250000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P05U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (14661330081145702825453938970496082653218489) (6253723966770016940941164978187675506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P05LogArgument = N3.frac (14661330081145702825453938970496082653218489) (6253723966770016940941164978187675506250000) := rfl
  have hInt23 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14661330081145702825453938970496082653218489 : Int) * 6253723966770016940941164978187675506250000 = (14661330081145702825453938970496082653218489 : Int) * 6253723966770016940941164978187675506250000 := rfl
  have hBridge26 : ((q11EdgeS000G022082P05U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P05AtanArgument_exact : q11EdgeS000G022082P05U / q11EdgeS000G022082Y = q11EdgeS000G022082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P05U = N3.frac (3827736551558805878933) (2500744682443615022500) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98807757825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3827736551558805878933 : Int) * 1000297872977446009 * (98807757825000000000 : Int) = (3827736551558805878933 : Int) * 2500744682443615022500 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P05U / q11EdgeS000G022082Y) = N3.frac (3827736551558805878933) (98807757825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P05AtanArgument = N3.frac (3827736551558805878933) (98807757825000000000) := rfl
  have hInt10 : (98807757825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (98807757825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827736551558805878933 : Int) * 98807757825000000000 = (3827736551558805878933 : Int) * 98807757825000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P05U / q11EdgeS000G022082Y) = q11EdgeS000G022082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P05LogK : Int := 1
def q11EdgeS000G022082P05LogDown : Rat := ((1288856286953 : Rat) / 1099511627776)
def q11EdgeS000G022082P05LogUp : Rat := ((644428143477 : Rat) / 549755813888)
def q11EdgeS000G022082P05LogY : Rat := ((189344659177 : Rat) / 2388367914729)
theorem q11EdgeS000G022082P05LogK_exact : logRed q11EdgeS000G022082P05LogArgument = q11EdgeS000G022082P05LogK := by
  have hBridge1 : q11EdgeS000G022082P05LogArgument = N3.frac (14661330081145702825453938970496082653218489) (6253723966770016940941164978187675506250000) := rfl
  have hInt2 : (6253723966770016940941164978187675506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2491433465302208628504697200963771508557591 : Int) * 14661330081145702825453938970496082653218489 + (5840956301253977462953485872129818194979066 : Int) * 6253723966770016940941164978187675506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P05LogArgument.num = (14661330081145702825453938970496082653218489 : Int) ∧ q11EdgeS000G022082P05LogArgument.den = (6253723966770016940941164978187675506250000 : Nat) := N3.canonical hInt2 (-2491433465302208628504697200963771508557591) (5840956301253977462953485872129818194979066) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14661330081145702825453938970496082653218489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14661330081145702825453938970496082653218489 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14661330081145702825453938970496082653218489 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6253723966770016940941164978187675506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6253723966770016940941164978187675506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6253723966770016940941164978187675506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12507447933540033881882329956375351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14661330081145702825453938970496082653218489 : Int) * 1 * (12507447933540033881882329956375351012500000 : Int) = (14661330081145702825453938970496082653218489 : Int) * 6253723966770016940941164978187675506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P05LogArgument / pow2z (1 : Int)) = N3.frac (14661330081145702825453938970496082653218489) (12507447933540033881882329956375351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12507447933540033881882329956375351012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12507447933540033881882329956375351012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14661330081145702825453938970496082653218489 : Int) * 3 ≤ (4 : Int) * 12507447933540033881882329956375351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6045801490723027051167502914013156090344533 rfl
  have hBridge42 : (q11EdgeS000G022082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12507447933540033881882329956375351012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12507447933540033881882329956375351012499999 rfl
  have hInt45 : (2 : Int) * 12507447933540033881882329956375351012500000 ≤ (14661330081145702825453938970496082653218489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18969094376357040712597156998737545934655467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14661330081145702825453938970496082653218489 : Int) - (Nat.log2 6253723966770016940941164978187675506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G022082P05LogDown_exact : rdn (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK) = q11EdgeS000G022082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogArgument = N3.frac (14661330081145702825453938970496082653218489) (6253723966770016940941164978187675506250000) := rfl
  have hInt10 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12507447933540033881882329956375351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14661330081145702825453938970496082653218489 : Int) * 1 * (12507447933540033881882329956375351012500000 : Int) = (14661330081145702825453938970496082653218489 : Int) * 6253723966770016940941164978187675506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK) = N3.frac (14661330081145702825453938970496082653218489) (12507447933540033881882329956375351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12507447933540033881882329956375351012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288856286953 : Int) * 12507447933540033881882329956375351012500000 ≤ (14661330081145702825453938970496082653218489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1365098661748077526772099928898675856650464 rfl
  have hInt18 : (14661330081145702825453938970496082653218489 : Int) * 1099511627776 < ((1288856286953 : Int)+1) * 12507447933540033881882329956375351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11142349271791956355110230027476675155849535 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK)) = N3.frac (1288856286953) 1099511627776 := root129_rdn_cert (1288856286953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P05LogDown = N3.frac (1288856286953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288856286953 : Int) * 1099511627776 = (1288856286953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK)) = q11EdgeS000G022082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P05LogUp_exact : rup (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK) = q11EdgeS000G022082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogArgument = N3.frac (14661330081145702825453938970496082653218489) (6253723966770016940941164978187675506250000) := rfl
  have hInt10 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12507447933540033881882329956375351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14661330081145702825453938970496082653218489 : Int) * 1 * (12507447933540033881882329956375351012500000 : Int) = (14661330081145702825453938970496082653218489 : Int) * 6253723966770016940941164978187675506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK) = N3.frac (14661330081145702825453938970496082653218489) (12507447933540033881882329956375351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12507447933540033881882329956375351012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288856286954 : Int)-1) * 12507447933540033881882329956375351012500000 < (14661330081145702825453938970496082653218489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1365098661748077526772099928898675856650463 rfl
  have hInt18 : (14661330081145702825453938970496082653218489 : Int) * 1099511627776 ≤ (1288856286954 : Int) * 12507447933540033881882329956375351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11142349271791956355110230027476675155849536 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK)) = N3.frac (1288856286954) 1099511627776 := root129_rup_cert (1288856286954 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P05LogUp = N3.frac (644428143477) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288856286954 : Int) * 549755813888 = (644428143477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P05LogArgument / pow2z q11EdgeS000G022082P05LogK)) = q11EdgeS000G022082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P05LogY_exact : logCoordinate q11EdgeS000G022082P05LogDown = q11EdgeS000G022082P05LogY := by
  have hBridge1 : q11EdgeS000G022082P05LogDown = N3.frac (1288856286953) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288856286953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189344659177 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P05LogDown - (1 : Rat)) = N3.frac (189344659177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288856286953 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388367914729 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P05LogDown + (1 : Rat)) = N3.frac (2388367914729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189344659177 : Int) * 1099511627776 * (2388367914729 : Int) = (189344659177 : Int) * 1099511627776 * (2388367914729 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P05LogDown - (1 : Rat)) / (q11EdgeS000G022082P05LogDown + (1 : Rat))) = N3.frac (189344659177) (2388367914729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P05LogDown = ((q11EdgeS000G022082P05LogDown - (1 : Rat)) / (q11EdgeS000G022082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P05LogDown = N3.frac (189344659177) (2388367914729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt23 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189344659177 : Int) * 2388367914729 = (189344659177 : Int) * 2388367914729 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P05LogDown = q11EdgeS000G022082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P05LogH0 : Rat := ((776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804 : Rat) / 775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795)
def q11EdgeS000G022082P05LogH1 : Rat := ((45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921 : Rat) / 135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995)
def q11EdgeS000G022082P05LogH2 : Rat := ((4785548016244468012115001799790371134804991647037280691932492534193525944864 : Rat) / 23820279018530574664138626956236221986643436806330785991528153819077398107195)
def q11EdgeS000G022082P05LogH3 : Rat := ((119896085302214847269255072861697824078047242652765 : Rat) / 835169034103697892867884116402479751907359403225679)
def q11EdgeS000G022082P05LogH4 : Rat := ((2335925068770598465904956 : Rat) / 20915771419058823322192617)
def q11EdgeS000G022082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P05LogP1 : Rat := ((35851399958854290317329 : Rat) / 5704301296106951815143441)
def q11EdgeS000G022082P05LogP2 : Rat := ((1285322879009737409458347246490646083517694241 : Rat) / 32539053276767450371476004535161548775611405320481)
def q11EdgeS000G022082P05LogP3 : Rat := ((46080624611644177733225471720391298521231495228362803927730285802289 : Rat) / 185612563780757724655625664594048483012806001088291838895024575213590115121)
def q11EdgeS000G022082P05LogP4 : Rat := ((1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081 : Rat) / 1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361)
def q11EdgeS000G022082P05LogP5 : Rat := ((59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649 : Rat) / 6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201)
def q11EdgeS000G022082P05LogP6 : Rat := ((2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521 : Rat) / 34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641)
theorem q11EdgeS000G022082P05LogH6_exact : hsum (q11EdgeS000G022082P05LogY ^ 2) 6 0 = q11EdgeS000G022082P05LogH6 := by
  have hBridge1 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt2 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge6 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge8 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P05LogH5_exact : hsum (q11EdgeS000G022082P05LogY ^ 2) 5 1 = q11EdgeS000G022082P05LogH5 := by
  have hBridge1 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt2 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge6 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge8 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35851399958854290317329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5704301296106951815143441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH6)) = q11EdgeS000G022082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 5 0 q11EdgeS000G022082P05LogH6 q11EdgeS000G022082P05LogH5 q11EdgeS000G022082P05LogH6_exact hBridge32
theorem q11EdgeS000G022082P05LogH4_exact : hsum (q11EdgeS000G022082P05LogY ^ 2) 4 2 = q11EdgeS000G022082P05LogH4 := by
  have hBridge1 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt2 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge6 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge8 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogH4 = N3.frac (2335925068770598465904956) (20915771419058823322192617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62747314257176469966577851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35851399958854290317329 : Int) * (1 : Int) * (62747314257176469966577851 : Int) = (35851399958854290317329 : Int) * 5704301296106951815143441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH5) = N3.frac (35851399958854290317329) (62747314257176469966577851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62747314257176469966577851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20915771419058823322192617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62747314257176469966577851 + (35851399958854290317329 : Int) * 9) * (20915771419058823322192617 : Int) = (2335925068770598465904956 : Int) * 9 * 62747314257176469966577851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH5)) = N3.frac (2335925068770598465904956) (20915771419058823322192617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20915771419058823322192617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20915771419058823322192617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2335925068770598465904956 : Int) * 20915771419058823322192617 = (2335925068770598465904956 : Int) * 20915771419058823322192617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH5)) = q11EdgeS000G022082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 4 1 q11EdgeS000G022082P05LogH5 q11EdgeS000G022082P05LogH4 q11EdgeS000G022082P05LogH5_exact hBridge32
theorem q11EdgeS000G022082P05LogH3_exact : hsum (q11EdgeS000G022082P05LogY ^ 2) 3 3 = q11EdgeS000G022082P05LogH3 := by
  have hBridge1 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt2 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge6 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge8 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogH3 = N3.frac (119896085302214847269255072861697824078047242652765) (835169034103697892867884116402479751907359403225679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P05LogH4 = N3.frac (2335925068770598465904956) (20915771419058823322192617) := rfl
  have hInt19 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20915771419058823322192617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119309862014813984695412016628925678843908486175097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35851399958854290317329 : Int) * (2335925068770598465904956 : Int) * (119309862014813984695412016628925678843908486175097 : Int) = (83746183914408939120436604681735033448393782524 : Int) * 5704301296106951815143441 * 20915771419058823322192617 := rfl
  have hBridge23 : ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH4) = N3.frac (83746183914408939120436604681735033448393782524) (119309862014813984695412016628925678843908486175097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119309862014813984695412016628925678843908486175097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (835169034103697892867884116402479751907359403225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119309862014813984695412016628925678843908486175097 + (83746183914408939120436604681735033448393782524 : Int) * 7) * (835169034103697892867884116402479751907359403225679 : Int) = (119896085302214847269255072861697824078047242652765 : Int) * 7 * 119309862014813984695412016628925678843908486175097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH4)) = N3.frac (119896085302214847269255072861697824078047242652765) (835169034103697892867884116402479751907359403225679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (835169034103697892867884116402479751907359403225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (835169034103697892867884116402479751907359403225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119896085302214847269255072861697824078047242652765 : Int) * 835169034103697892867884116402479751907359403225679 = (119896085302214847269255072861697824078047242652765 : Int) * 835169034103697892867884116402479751907359403225679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH4)) = q11EdgeS000G022082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 3 2 q11EdgeS000G022082P05LogH4 q11EdgeS000G022082P05LogH3 q11EdgeS000G022082P05LogH4_exact hBridge32
theorem q11EdgeS000G022082P05LogH2_exact : hsum (q11EdgeS000G022082P05LogY ^ 2) 2 4 = q11EdgeS000G022082P05LogH2 := by
  have hBridge1 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt2 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge6 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge8 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogH2 = N3.frac (4785548016244468012115001799790371134804991647037280691932492534193525944864) (23820279018530574664138626956236221986643436806330785991528153819077398107195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P05LogH3 = N3.frac (119896085302214847269255072861697824078047242652765) (835169034103697892867884116402479751907359403225679) := rfl
  have hInt19 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (835169034103697892867884116402479751907359403225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4764055803706114932827725391247244397328687361266157198305630763815479621439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35851399958854290317329 : Int) * (119896085302214847269255072861697824078047242652765 : Int) * (4764055803706114932827725391247244397328687361266157198305630763815479621439 : Int) = (4298442507670615857455281708625347495260857154224698725372354075609264685 : Int) * 5704301296106951815143441 * 835169034103697892867884116402479751907359403225679 := rfl
  have hBridge23 : ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH3) = N3.frac (4298442507670615857455281708625347495260857154224698725372354075609264685) (4764055803706114932827725391247244397328687361266157198305630763815479621439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4764055803706114932827725391247244397328687361266157198305630763815479621439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23820279018530574664138626956236221986643436806330785991528153819077398107195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4764055803706114932827725391247244397328687361266157198305630763815479621439 + (4298442507670615857455281708625347495260857154224698725372354075609264685 : Int) * 5) * (23820279018530574664138626956236221986643436806330785991528153819077398107195 : Int) = (4785548016244468012115001799790371134804991647037280691932492534193525944864 : Int) * 5 * 4764055803706114932827725391247244397328687361266157198305630763815479621439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH3)) = N3.frac (4785548016244468012115001799790371134804991647037280691932492534193525944864) (23820279018530574664138626956236221986643436806330785991528153819077398107195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23820279018530574664138626956236221986643436806330785991528153819077398107195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23820279018530574664138626956236221986643436806330785991528153819077398107195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4785548016244468012115001799790371134804991647037280691932492534193525944864 : Int) * 23820279018530574664138626956236221986643436806330785991528153819077398107195 = (4785548016244468012115001799790371134804991647037280691932492534193525944864 : Int) * 23820279018530574664138626956236221986643436806330785991528153819077398107195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH3)) = q11EdgeS000G022082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 2 3 q11EdgeS000G022082P05LogH3 q11EdgeS000G022082P05LogH2 q11EdgeS000G022082P05LogH3_exact hBridge32
theorem q11EdgeS000G022082P05LogH1_exact : hsum (q11EdgeS000G022082P05LogY ^ 2) 1 5 = q11EdgeS000G022082P05LogH1 := by
  have hBridge1 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt2 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge6 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge8 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogH1 = N3.frac (45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921) (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P05LogH2 = N3.frac (4785548016244468012115001799790371134804991647037280691932492534193525944864) (23820279018530574664138626956236221986643436806330785991528153819077398107195) := rfl
  have hInt19 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23820279018530574664138626956236221986643436806330785991528153819077398107195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35851399958854290317329 : Int) * (4785548016244468012115001799790371134804991647037280691932492534193525944864 : Int) * (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) = (171568595952682151140662772041084950815136412155213953973863446664225343360851230578247261117748256 : Int) * 5704301296106951815143441 * 23820279018530574664138626956236221986643436806330785991528153819077398107195 := rfl
  have hBridge23 : ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH2) = N3.frac (171568595952682151140662772041084950815136412155213953973863446664225343360851230578247261117748256) (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 + (171568595952682151140662772041084950815136412155213953973863446664225343360851230578247261117748256 : Int) * 3) * (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) = (45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921 : Int) * 3 * 135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH2)) = N3.frac (45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921) (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921 : Int) * 135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 = (45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921 : Int) * 135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH2)) = q11EdgeS000G022082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 1 4 q11EdgeS000G022082P05LogH2 q11EdgeS000G022082P05LogH1 q11EdgeS000G022082P05LogH2_exact hBridge32
theorem q11EdgeS000G022082P05LogH0_exact : hsum (q11EdgeS000G022082P05LogY ^ 2) 0 6 = q11EdgeS000G022082P05LogH0 := by
  have hBridge1 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt2 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge6 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge8 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P05LogH0 = N3.frac (776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804) (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P05LogH1 = N3.frac (45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921) (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995) := rfl
  have hInt19 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35851399958854290317329 : Int) * (45464251422297077867982597007420585645991786266718782213451761820583544175074412793819697551390800921 : Int) * (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) = (1629957061570682567514393618134517585483564186910268070991878373458229025791894390200501977091325429851914212922092555460009 : Int) * 5704301296106951815143441 * 135878048479033187150525802706138502085529949563690704778433695121757956495140684689724350870819157995 := rfl
  have hBridge23 : ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH1) = N3.frac (1629957061570682567514393618134517585483564186910268070991878373458229025791894390200501977091325429851914212922092555460009) (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 + (1629957061570682567514393618134517585483564186910268070991878373458229025791894390200501977091325429851914212922092555460009 : Int) * 1) * (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) = (776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804 : Int) * 1 * 775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH1)) = N3.frac (776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804) (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804 : Int) * 775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 = (776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804 : Int) * 775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P05LogY ^ 2) * q11EdgeS000G022082P05LogH1)) = q11EdgeS000G022082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 0 5 q11EdgeS000G022082P05LogH1 q11EdgeS000G022082P05LogH0 q11EdgeS000G022082P05LogH1_exact hBridge32
theorem q11EdgeS000G022082P05LogP0_exact : (q11EdgeS000G022082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P05LogP0 := by
  have hBridge1 : q11EdgeS000G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P05LogP1_exact : (q11EdgeS000G022082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P05LogP1 := by
  have hBridge1 : q11EdgeS000G022082P05LogP1 = N3.frac (35851399958854290317329) (5704301296106951815143441) := rfl
  have hBridge2 : q11EdgeS000G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt4 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge8 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge10 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35851399958854290317329 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 1 * 5704301296106951815143441 := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogP0 * (q11EdgeS000G022082P05LogY ^ 2)) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35851399958854290317329 : Int) * 5704301296106951815143441 = (35851399958854290317329 : Int) * 5704301296106951815143441 := rfl
  have hBridge19 : (q11EdgeS000G022082P05LogP0 * (q11EdgeS000G022082P05LogY ^ 2)) = q11EdgeS000G022082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 0 q11EdgeS000G022082P05LogP0 q11EdgeS000G022082P05LogP1 q11EdgeS000G022082P05LogP0_exact hBridge19
theorem q11EdgeS000G022082P05LogP2_exact : (q11EdgeS000G022082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P05LogP2 := by
  have hBridge1 : q11EdgeS000G022082P05LogP2 = N3.frac (1285322879009737409458347246490646083517694241) (32539053276767450371476004535161548775611405320481) := rfl
  have hBridge2 : q11EdgeS000G022082P05LogP1 = N3.frac (35851399958854290317329) (5704301296106951815143441) := rfl
  have hBridge3 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt4 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge8 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge10 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge9.trans hBridge8
  have hInt11 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32539053276767450371476004535161548775611405320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35851399958854290317329 : Int) * (35851399958854290317329 : Int) * (32539053276767450371476004535161548775611405320481 : Int) = (1285322879009737409458347246490646083517694241 : Int) * 5704301296106951815143441 * 5704301296106951815143441 := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogP1 * (q11EdgeS000G022082P05LogY ^ 2)) = N3.frac (1285322879009737409458347246490646083517694241) (32539053276767450371476004535161548775611405320481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32539053276767450371476004535161548775611405320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32539053276767450371476004535161548775611405320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1285322879009737409458347246490646083517694241 : Int) * 32539053276767450371476004535161548775611405320481 = (1285322879009737409458347246490646083517694241 : Int) * 32539053276767450371476004535161548775611405320481 := rfl
  have hBridge19 : (q11EdgeS000G022082P05LogP1 * (q11EdgeS000G022082P05LogY ^ 2)) = q11EdgeS000G022082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 1 q11EdgeS000G022082P05LogP1 q11EdgeS000G022082P05LogP2 q11EdgeS000G022082P05LogP1_exact hBridge19
theorem q11EdgeS000G022082P05LogP3_exact : (q11EdgeS000G022082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P05LogP3 := by
  have hBridge1 : q11EdgeS000G022082P05LogP3 = N3.frac (46080624611644177733225471720391298521231495228362803927730285802289) (185612563780757724655625664594048483012806001088291838895024575213590115121) := rfl
  have hBridge2 : q11EdgeS000G022082P05LogP2 = N3.frac (1285322879009737409458347246490646083517694241) (32539053276767450371476004535161548775611405320481) := rfl
  have hBridge3 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt4 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge8 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge10 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge9.trans hBridge8
  have hInt11 : (32539053276767450371476004535161548775611405320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185612563780757724655625664594048483012806001088291838895024575213590115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1285322879009737409458347246490646083517694241 : Int) * (35851399958854290317329 : Int) * (185612563780757724655625664594048483012806001088291838895024575213590115121 : Int) = (46080624611644177733225471720391298521231495228362803927730285802289 : Int) * 32539053276767450371476004535161548775611405320481 * 5704301296106951815143441 := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogP2 * (q11EdgeS000G022082P05LogY ^ 2)) = N3.frac (46080624611644177733225471720391298521231495228362803927730285802289) (185612563780757724655625664594048483012806001088291838895024575213590115121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185612563780757724655625664594048483012806001088291838895024575213590115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185612563780757724655625664594048483012806001088291838895024575213590115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46080624611644177733225471720391298521231495228362803927730285802289 : Int) * 185612563780757724655625664594048483012806001088291838895024575213590115121 = (46080624611644177733225471720391298521231495228362803927730285802289 : Int) * 185612563780757724655625664594048483012806001088291838895024575213590115121 := rfl
  have hBridge19 : (q11EdgeS000G022082P05LogP2 * (q11EdgeS000G022082P05LogY ^ 2)) = q11EdgeS000G022082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 2 q11EdgeS000G022082P05LogP2 q11EdgeS000G022082P05LogP3 q11EdgeS000G022082P05LogP2_exact hBridge19
theorem q11EdgeS000G022082P05LogP4_exact : (q11EdgeS000G022082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P05LogP4 := by
  have hBridge1 : q11EdgeS000G022082P05LogP4 = N3.frac (1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081) (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361) := rfl
  have hBridge2 : q11EdgeS000G022082P05LogP3 = N3.frac (46080624611644177733225471720391298521231495228362803927730285802289) (185612563780757724655625664594048483012806001088291838895024575213590115121) := rfl
  have hBridge3 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt4 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge8 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge10 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge9.trans hBridge8
  have hInt11 : (185612563780757724655625664594048483012806001088291838895024575213590115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46080624611644177733225471720391298521231495228362803927730285802289 : Int) * (35851399958854290317329 : Int) * (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 : Int) = (1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081 : Int) * 185612563780757724655625664594048483012806001088291838895024575213590115121 * 5704301296106951815143441 := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogP3 * (q11EdgeS000G022082P05LogY ^ 2)) = N3.frac (1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081) (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081 : Int) * 1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 = (1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081 : Int) * 1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 := rfl
  have hBridge19 : (q11EdgeS000G022082P05LogP3 * (q11EdgeS000G022082P05LogY ^ 2)) = q11EdgeS000G022082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 3 q11EdgeS000G022082P05LogP3 q11EdgeS000G022082P05LogP4 q11EdgeS000G022082P05LogP3_exact hBridge19
theorem q11EdgeS000G022082P05LogP5_exact : (q11EdgeS000G022082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P05LogP5 := by
  have hBridge1 : q11EdgeS000G022082P05LogP5 = N3.frac (59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649) (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201) := rfl
  have hBridge2 : q11EdgeS000G022082P05LogP4 = N3.frac (1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081) (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361) := rfl
  have hBridge3 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt4 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge8 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge10 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge9.trans hBridge8
  have hInt11 : (1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1652054903305880071318104244025119251690363088112156651645899012536072764344623333164566081 : Int) * (35851399958854290317329 : Int) * (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 : Int) = (59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649 : Int) * 1058789988148310549224876384723157159108025581015771725546236585364347712949148192387462474318071361 * 5704301296106951815143441 := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogP4 * (q11EdgeS000G022082P05LogY ^ 2)) = N3.frac (59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649) (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649 : Int) * 6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 = (59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649 : Int) * 6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 := rfl
  have hBridge19 : (q11EdgeS000G022082P05LogP4 * (q11EdgeS000G022082P05LogY ^ 2)) = q11EdgeS000G022082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 4 q11EdgeS000G022082P05LogP4 q11EdgeS000G022082P05LogP5 q11EdgeS000G022082P05LogP4_exact hBridge19
theorem q11EdgeS000G022082P05LogP6_exact : (q11EdgeS000G022082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P05LogP6 := by
  have hBridge1 : q11EdgeS000G022082P05LogP6 = N3.frac (2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521) (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641) := rfl
  have hBridge2 : q11EdgeS000G022082P05LogP5 = N3.frac (59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649) (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201) := rfl
  have hBridge3 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hInt4 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge8 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge10 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge9.trans hBridge8
  have hInt11 : (6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59228481092405457357597030196159742516927795423922550582301767182385133754670702215053346907455759445116079917649 : Int) * (35851399958854290317329 : Int) * (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 : Int) = (2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521 : Int) * 6039657101699472017242098353929329169899733949987341153489234288855798472478659162164117328576888241509742480137128689093201 * 5704301296106951815143441 := rfl
  have hBridge15 : (q11EdgeS000G022082P05LogP5 * (q11EdgeS000G022082P05LogY ^ 2)) = N3.frac (2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521) (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521 : Int) * 34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 = (2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521 : Int) * 34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 := rfl
  have hBridge19 : (q11EdgeS000G022082P05LogP5 * (q11EdgeS000G022082P05LogY ^ 2)) = q11EdgeS000G022082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05LogY ^ 2) 5 q11EdgeS000G022082P05LogP5 q11EdgeS000G022082P05LogP6 q11EdgeS000G022082P05LogP5_exact hBridge19
def q11EdgeS000G022082P05LogPositive : QI := ⟨((14637872173 : Rat) / 17179869184), ((468411909537 : Rat) / 549755813888)⟩
theorem q11EdgeS000G022082P05LogPositive_exact : logPos q11EdgeS000G022082P05LogArgument q11EdgeS000G022082P05LogK = q11EdgeS000G022082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P05LogArgument q11EdgeS000G022082P05LogK q11EdgeS000G022082P05LogDown q11EdgeS000G022082P05LogUp q11EdgeS000G022082P05LogY q11EdgeS000G022082P05LogH0 q11EdgeS000G022082P05LogP6 q11EdgeS000G022082P05LogPositive
    q11EdgeS000G022082P05LogDown_exact q11EdgeS000G022082P05LogUp_exact q11EdgeS000G022082P05LogY_exact q11EdgeS000G022082P05LogH0_exact q11EdgeS000G022082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P05LogDown = N3.frac (1288856286953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082P05LogUp = N3.frac (644428143477) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G022082P05LogY = N3.frac (189344659177) (2388367914729) := rfl
  have hBridge7 : q11EdgeS000G022082P05LogH0 = N3.frac (776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804) (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795) := rfl
  have hBridge8 : q11EdgeS000G022082P05LogP6 = N3.frac (2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521) (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288856286953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288856286952 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388367914729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388367914728 rfl
  have hInt15 : (0 : Int) * 2388367914729 ≤ (189344659177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189344659177 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G022082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189344659177 : Int) * (776719285113002924780250349039065094389282754435285716102110278776619032993886486867928892477791983090268865830520274322420804 : Int) * (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 : Int) = (147067648315924628723520669959537069755856078100032959017970451665427387318598754780633882358078602079729905625974202386167311742954318308 : Int) * 2388367914729 * 775089328051432242212735955420930576803799190248375448031118400403160803968094592477728390500700657660416951617598181766960795 := rfl
  have hBridge21 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0) = N3.frac (147067648315924628723520669959537069755856078100032959017970451665427387318598754780633882358078602079729905625974202386167311742954318308) (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (147067648315924628723520669959537069755856078100032959017970451665427387318598754780633882358078602079729905625974202386167311742954318308 : Int) * (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 : Int) = (294135296631849257447041339919074139511712156200065918035940903330854774637197509561267764716157204159459811251948404772334623485908636616 : Int) * 1 * 1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) = N3.frac (294135296631849257447041339919074139511712156200065918035940903330854774637197509561267764716157204159459811251948404772334623485908636616) (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82284108320850977664950499294036154384840145121508599071914200329921958111402164754190931791549392683724611536790699878016275913416157742443930822090793192617289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189344659177 : Int) * (2123423964599267125936470694093479069387861280702210701648469641320761793049502869830963811716916030987726632397122906930830888397639521 : Int) * (82284108320850977664950499294036154384840145121508599071914200329921958111402164754190931791549392683724611536790699878016275913416157742443930822090793192617289 : Int) = (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217 : Int) * 2388367914729 * 34452023833265854320340568557189166755256134527407186144870627176877770976225846966608633376947844456735417744282500163596793862368934427402032844641 := rfl
  have hBridge31 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) = N3.frac (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217) (82284108320850977664950499294036154384840145121508599071914200329921958111402164754190931791549392683724611536790699878016275913416157742443930822090793192617289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388367914729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189344659177 : Int) * (189344659177 : Int) * (5704301296106951815143441 : Int) = (35851399958854290317329 : Int) * 2388367914729 * 2388367914729 := rfl
  have hBridge36 : (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) = N3.frac (35851399958854290317329) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G022082P05LogY ^ 2) = (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogY) := pow_two q11EdgeS000G022082P05LogY
  have hBridge38 : (q11EdgeS000G022082P05LogY ^ 2) = N3.frac (35851399958854290317329) (5704301296106951815143441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5704301296106951815143441 - (35851399958854290317329 : Int) * 1) * (5704301296106951815143441 : Int) = (5668449896148097524826112 : Int) * 1 * 5704301296106951815143441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2)) = N3.frac (5668449896148097524826112) (5704301296106951815143441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82284108320850977664950499294036154384840145121508599071914200329921958111402164754190931791549392683724611536790699878016275913416157742443930822090793192617289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5704301296106951815143441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81766954628481708364333424593358022436553906337140936891939369260246905515040886653145172383767354199127119817105280569083625896734286085549501569159917100597248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5668449896148097524826112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217 : Int) * 5704301296106951815143441 * (81766954628481708364333424593358022436553906337140936891939369260246905515040886653145172383767354199127119817105280569083625896734286085549501569159917100597248 : Int) = (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217 : Int) * 82284108320850977664950499294036154384840145121508599071914200329921958111402164754190931791549392683724611536790699878016275913416157742443930822090793192617289 * (5668449896148097524826112 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))) = N3.frac (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217) (81766954628481708364333424593358022436553906337140936891939369260246905515040886653145172383767354199127119817105280569083625896734286085549501569159917100597248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81766954628481708364333424593358022436553906337140936891939369260246905515040886653145172383767354199127119817105280569083625896734286085549501569159917100597248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217 : Int) * (40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 : Int) = (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217 : Int) * 1 * 81766954628481708364333424593358022436553906337140936891939369260246905515040886653145172383767354199127119817105280569083625896734286085549501569159917100597248 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2)))) = N3.frac (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217) (40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G022082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G022082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G022082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G022082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644428143477 : Int) * 1099511627776 - (1288856286953 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G022082P05LogUp - q11EdgeS000G022082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288856286953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288856286953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288856286953 : Int) = (1 : Int) * 1099511627776 * (1288856286953 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G022082P05LogUp - q11EdgeS000G022082P05LogDown) / q11EdgeS000G022082P05LogDown) = N3.frac (1) (1288856286953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((294135296631849257447041339919074139511712156200065918035940903330854774637197509561267764716157204159459811251948404772334623485908636616 : Int) * 40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 - (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217 : Int) * 1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555) * (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) = (2500936787469288881877851583164650535569299536955083085061943479240057053502408414130781973186867237580409902622827920455505701543818809937442141635533747138501943 : Int) * 1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 * 40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) = N3.frac (2500936787469288881877851583164650535569299536955083085061943479240057053502408414130781973186867237580409902622827920455505701543818809937442141635533747138501943) (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G022082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2500936787469288881877851583164650535569299536955083085061943479240057053502408414130781973186867237580409902622827920455505701543818809937442141635533747138501943 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240) * (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 : Int) = (1278988799546481532246512553442148050244050376752836444225359326333673162504296002723957523947278384056430637061393037641409049754809317926959548386321338615825943062511667515783 : Int) * 15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) + ((q11EdgeS000G022082P05LogK : Rat) * L2.lo)) = N3.frac (1278988799546481532246512553442148050244050376752836444225359326333673162504296002723957523947278384056430637061393037641409049754809317926959548386321338615825943062511667515783) (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((294135296631849257447041339919074139511712156200065918035940903330854774637197509561267764716157204159459811251948404772334623485908636616 : Int) * 40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 + (402058986865322347344421380527378421371427728215514812534071516299511077838961528377427238530960265092898669881279203328197665677075178755050534217 : Int) * 1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555) * (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) = (2500936787469598467297737881372105740032305618339539084412669425645708288569959037660717973563717856554078742026949452431314286530381522140013489523175136049849033 : Int) * 1851198482166901029195469022654569465161565049778371220393963362672599242273745230483453205394999841949848934539605852806178062582046049555 * 40883477314240854182166712296679011218276953168570468445969684630123452757520443326572586191883677099563559908552640284541812948367143042774750784579958550298624 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) = N3.frac (2500936787469598467297737881372105740032305618339539084412669425645708288569959037660717973563717856554078742026949452431314286530381522140013489523175136049849033) (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288856286953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2500936787469598467297737881372105740032305618339539084412669425645708288569959037660717973563717856554078742026949452431314286530381522140013489523175136049849033 : Int) * 1288856286953 + (1 : Int) * 15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240) * (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) = (2500936787481810952836520620522026939101001875298764633076950590097148438399336575044469832422258524129863028874590699221951934332543787134126814220167986512487113 : Int) * 15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 * 1288856286953 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) + ((q11EdgeS000G022082P05LogUp - q11EdgeS000G022082P05LogDown) / q11EdgeS000G022082P05LogDown)) = N3.frac (2500936787481810952836520620522026939101001875298764633076950590097148438399336575044469832422258524129863028874590699221951934332543787134126814220167986512487113) (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G022082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2500936787481810952836520620522026939101001875298764633076950590097148438399336575044469832422258524129863028874590699221951934332543787134126814220167986512487113 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240) * (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 : Int) = (1278988799547675729994163575029840228244675655471584819863753084900242587634055456449418090329403919757246178513384881289344745722819051480486738649092524437879227617189943963257 : Int) * 15740138765982728860134184234221419319036626969899630351698328582597529311645370680730445683875215683331970564792766509548597985121350071468279052063284041864970240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) + ((q11EdgeS000G022082P05LogUp - q11EdgeS000G022082P05LogDown) / q11EdgeS000G022082P05LogDown)) + ((q11EdgeS000G022082P05LogK : Rat) * L2.hi)) = N3.frac (1278988799547675729994163575029840228244675655471584819863753084900242587634055456449418090329403919757246178513384881289344745722819051480486738649092524437879227617189943963257) (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936823819072 : Int) * 1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 ≤ (1278988799546481532246512553442148050244050376752836444225359326333673162504296002723957523947278384056430637061393037641409049754809317926959548386321338615825943062511667515783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1255758680542240795887142551443687127594159323235907229406201642196784054453438938207398317533891579481231856872705118379691647097214038450425914564831947224498073270668501188608 rfl
  have hInt114 : (1278988799546481532246512553442148050244050376752836444225359326333673162504296002723957523947278384056430637061393037641409049754809317926959548386321338615825943062511667515783 : Int) * 1099511627776 < ((936823819072 : Int)+1) * 1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245337927236568642831098590278173693084229937046573997676845135776155371171920661929401083165267631041607743193743714089161157575155925335535146155924968999501926729331498811391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) + ((q11EdgeS000G022082P05LogK : Rat) * L2.lo))) = N3.frac (936823819072) 1099511627776 := root129_rdn_cert (936823819072 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936823819074 : Int)-1) * 1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 < (1278988799547675729994163575029840228244675655471584819863753084900242587634055456449418090329403919757246178513384881289344745722819051480486738649092524437879227617189943963257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067696382169638983441643970412063656780488250479650645890647944758221613833774096180349906014429281556746823623319221872661004875569866759668549679654610322129086018928804626431 rfl
  have hInt118 : (1278988799547675729994163575029840228244675655471584819863753084900242587634055456449418090329403919757246178513384881289344745722819051480486738649092524437879227617189943963257 : Int) * 1099511627776 ≤ (936823819074 : Int) * 1501096607778809438718241141721860820678389260282481227083046777972939425625359600136799400699159210522839600066448832468852804672369963785961060720756916224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433400225609170455276597171309797163897901009802830581192398833214717811791585503956449494684729928966092776443129610596191799796800097026292511041102305901870913981071195373568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) + ((q11EdgeS000G022082P05LogUp - q11EdgeS000G022082P05LogDown) / q11EdgeS000G022082P05LogDown)) + ((q11EdgeS000G022082P05LogK : Rat) * L2.hi))) = N3.frac (936823819074) 1099511627776 := root129_rup_cert (936823819074 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G022082P05LogPositive.lo = N3.frac (14637872173) (17179869184) := rfl
  have hBridge121 : q11EdgeS000G022082P05LogPositive.hi = N3.frac (468411909537) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936823819072 : Int) * 17179869184 = (14637872173 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) + ((q11EdgeS000G022082P05LogK : Rat) * L2.lo))) = q11EdgeS000G022082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936823819074 : Int) * 549755813888 = (468411909537 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P05LogY * q11EdgeS000G022082P05LogP6) / ((1 : Rat) - (q11EdgeS000G022082P05LogY ^ 2))))) + ((q11EdgeS000G022082P05LogUp - q11EdgeS000G022082P05LogDown) / q11EdgeS000G022082P05LogDown)) + ((q11EdgeS000G022082P05LogK : Rat) * L2.hi))) = q11EdgeS000G022082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G022082P05LogValue : QI := ⟨((14637872173 : Rat) / 17179869184), ((468411909537 : Rat) / 549755813888)⟩
theorem q11EdgeS000G022082P05LogValue_exact : logI q11EdgeS000G022082P05LogArgument = q11EdgeS000G022082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P05LogArgument q11EdgeS000G022082P05LogK q11EdgeS000G022082P05LogPositive q11EdgeS000G022082P05LogValue q11EdgeS000G022082P05LogK_exact q11EdgeS000G022082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P05LogArgument = N3.frac (14661330081145702825453938970496082653218489) (6253723966770016940941164978187675506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6253723966770016940941164978187675506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6253723966770016940941164978187675506249999 rfl
  have hInt7 : (0 : Int) * 6253723966770016940941164978187675506250000 < (14661330081145702825453938970496082653218489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14661330081145702825453938970496082653218488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P05LogPositive.lo = N3.frac (14637872173) (17179869184) := rfl
  have hBridge10 : q11EdgeS000G022082P05LogPositive.hi = N3.frac (468411909537) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G022082P05LogValue.lo = N3.frac (14637872173) (17179869184) := rfl
  have hBridge12 : q11EdgeS000G022082P05LogValue.hi = N3.frac (468411909537) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14637872173 : Int) * 17179869184 = (14637872173 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS000G022082P05LogPositive.lo = q11EdgeS000G022082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (468411909537 : Int) * 549755813888 = (468411909537 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G022082P05LogPositive.hi = q11EdgeS000G022082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P05AtanMagnitude : Rat := ((3827736551558805878933 : Rat) / 98807757825000000000)
def q11EdgeS000G022082P05AtanReduced : Rat := ((98807757825000000000 : Rat) / 3827736551558805878933)
def q11EdgeS000G022082P05AtanRatio : Rat := ((98807757825000000000 : Rat) / 3827736551558805878933)
def q11EdgeS000G022082P05AtanDown : Rat := ((28382381383 : Rat) / 1099511627776)
def q11EdgeS000G022082P05AtanUp : Rat := ((3547797673 : Rat) / 137438953472)
def q11EdgeS000G022082P05AtanIndex : Nat := 0
theorem q11EdgeS000G022082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P05AtanArgument = q11EdgeS000G022082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P05AtanArgument = N3.frac (3827736551558805878933) (98807757825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98807757825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98807757824999999999 rfl
  have hInt5 : (0 : Int) * 98807757825000000000 ≤ (3827736551558805878933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827736551558805878933 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P05AtanMagnitude = N3.frac (3827736551558805878933) (98807757825000000000) := rfl
  have hInt8 : (98807757825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98807757825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827736551558805878933 : Int) * 98807757825000000000 = (3827736551558805878933 : Int) * 98807757825000000000 := rfl
  have hBridge11 : q11EdgeS000G022082P05AtanArgument = q11EdgeS000G022082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P05AtanMagnitude = q11EdgeS000G022082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P05AtanMagnitude = N3.frac (3827736551558805878933) (98807757825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98807757825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98807757824999999999 rfl
  have hInt5 : (1 : Int) * 98807757825000000000 < (3827736551558805878933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3728928793733805878932 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (98807757825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 98807757825000000000 * (3827736551558805878933 : Int) = (98807757825000000000 : Int) * 1 * (3827736551558805878933 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P05AtanMagnitude) = N3.frac (98807757825000000000) (3827736551558805878933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P05AtanReduced = N3.frac (98807757825000000000) (3827736551558805878933) := rfl
  have hInt14 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (98807757825000000000 : Int) * 3827736551558805878933 = (98807757825000000000 : Int) * 3827736551558805878933 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P05AtanMagnitude) = q11EdgeS000G022082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P05AtanIndex_exact : atIdx q11EdgeS000G022082P05AtanReduced = q11EdgeS000G022082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P05AtanReduced = N3.frac (98807757825000000000) (3827736551558805878933) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3827736551558805878933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827736551558805878932 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (98807757825000000000 : Int) * 8 < (1 : Int) * 3827736551558805878933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3037274488958805878932 rfl
  have hBridge13 : q11EdgeS000G022082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P05AtanIndex]
theorem q11EdgeS000G022082P05AtanRatio_exact : (q11EdgeS000G022082P05AtanReduced - (q11EdgeS000G022082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P05AtanReduced * ((q11EdgeS000G022082P05AtanIndex : Rat) / 4)) = q11EdgeS000G022082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P05AtanReduced = N3.frac (98807757825000000000) (3827736551558805878933) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((98807757825000000000 : Int) * 1 - (0 : Int) * 3827736551558805878933) * (3827736551558805878933 : Int) = (98807757825000000000 : Int) * 3827736551558805878933 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P05AtanReduced - ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (98807757825000000000) (3827736551558805878933) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98807757825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827736551558805878933 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P05AtanReduced * ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P05AtanReduced * ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (98807757825000000000 : Int) * 1 * (3827736551558805878933 : Int) = (98807757825000000000 : Int) * 3827736551558805878933 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P05AtanReduced - ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P05AtanReduced * ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (98807757825000000000) (3827736551558805878933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P05AtanRatio = N3.frac (98807757825000000000) (3827736551558805878933) := rfl
  have hInt35 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3827736551558805878933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (98807757825000000000 : Int) * 3827736551558805878933 = (98807757825000000000 : Int) * 3827736551558805878933 := rfl
  have hBridge38 : ((q11EdgeS000G022082P05AtanReduced - ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P05AtanReduced * ((q11EdgeS000G022082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P05AtanDown_exact : rdn q11EdgeS000G022082P05AtanRatio = q11EdgeS000G022082P05AtanDown := by
  have hBridge1 : q11EdgeS000G022082P05AtanRatio = N3.frac (98807757825000000000) (3827736551558805878933) := rfl
  have hInt2 : 0 < (3827736551558805878933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28382381383 : Int) * 3827736551558805878933 ≤ (98807757825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3071279739261068895661 rfl
  have hInt4 : (98807757825000000000 : Int) * 1099511627776 < ((28382381383 : Int)+1) * 3827736551558805878933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756456812297736983271 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P05AtanRatio) = N3.frac (28382381383) 1099511627776 := root129_rdn_cert (28382381383 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28382381383 : Int) * 1099511627776 = (28382381383 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P05AtanRatio) = q11EdgeS000G022082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P05AtanUp_exact : rup q11EdgeS000G022082P05AtanRatio = q11EdgeS000G022082P05AtanUp := by
  have hBridge1 : q11EdgeS000G022082P05AtanRatio = N3.frac (98807757825000000000) (3827736551558805878933) := rfl
  have hInt2 : 0 < (3827736551558805878933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28382381384 : Int)-1) * 3827736551558805878933 < (98807757825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3071279739261068895660 rfl
  have hInt4 : (98807757825000000000 : Int) * 1099511627776 ≤ (28382381384 : Int) * 3827736551558805878933 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 756456812297736983272 rfl
  have hBridge5 : (rup q11EdgeS000G022082P05AtanRatio) = N3.frac (28382381384) 1099511627776 := root129_rup_cert (28382381384 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P05AtanUp = N3.frac (3547797673) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28382381384 : Int) * 137438953472 = (3547797673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P05AtanRatio) = q11EdgeS000G022082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P05AtanH0 : Rat := ((8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G022082P05AtanH1 : Rat := ((2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G022082P05AtanH2 : Rat := ((1223842541076409765233991111764897260947131307896057800959096641537726337813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G022082P05AtanH3 : Rat := ((144613715622052505955668491159080188334806036810719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G022082P05AtanH4 : Rat := ((13290933979604190336833735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G022082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P05AtanP1 : Rat := ((805559572970064992689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G022082P05AtanP2 : Rat := ((648926225603713465586494028256709623450721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G022082P05AtanP3 : Rat := ((522748733186403475244459525988444093013231152139331609816778769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G022082P05AtanP4 : Rat := ((421105246276281625773891910013794723079403101841792169550383068360586965179515419841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G022082P05AtanP5 : Rat := ((339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G022082P05AtanP6 : Rat := ((273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G022082P05AtanH6_exact : hsum (-q11EdgeS000G022082P05AtanDown ^ 2) 6 0 = q11EdgeS000G022082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge8 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (-805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P05AtanH5_exact : hsum (-q11EdgeS000G022082P05AtanDown ^ 2) 5 1 = q11EdgeS000G022082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge8 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (-805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-805559572970064992689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH6)) = q11EdgeS000G022082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P05AtanDown ^ 2) 5 0 q11EdgeS000G022082P05AtanH6 q11EdgeS000G022082P05AtanH5 q11EdgeS000G022082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d518334dab34930c : q11EdgeS000G022082P05AtanH4 = N3.frac (13290933979604190336833735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanH4_exact : hsum (-q11EdgeS000G022082P05AtanDown ^ 2) 4 2 = q11EdgeS000G022082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge8 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (-805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P05AtanH4 = N3.frac (13290933979604190336833735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d518334dab34930c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-805559572970064992689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-805559572970064992689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH5) = N3.frac (-805559572970064992689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-805559572970064992689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290933979604190336833735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH5)) = N3.frac (13290933979604190336833735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290933979604190336833735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290933979604190336833735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH5)) = q11EdgeS000G022082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P05AtanDown ^ 2) 4 1 q11EdgeS000G022082P05AtanH5 q11EdgeS000G022082P05AtanH4 q11EdgeS000G022082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77086fd1381a714b : q11EdgeS000G022082P05AtanH3 = N3.frac (144613715622052505955668491159080188334806036810719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanH3_exact : hsum (-q11EdgeS000G022082P05AtanDown ^ 2) 3 3 = q11EdgeS000G022082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge8 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (-805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P05AtanH3 = N3.frac (144613715622052505955668491159080188334806036810719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77086fd1381a714b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P05AtanH4 = N3.frac (13290933979604190336833735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d518334dab34930c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-805559572970064992689 : Int) * (13290933979604190336833735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10706639100983278070901039975975801590183563415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH4) = N3.frac (-10706639100983278070901039975975801590183563415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10706639100983278070901039975975801590183563415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144613715622052505955668491159080188334806036810719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH4)) = N3.frac (144613715622052505955668491159080188334806036810719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144613715622052505955668491159080188334806036810719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144613715622052505955668491159080188334806036810719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH4)) = q11EdgeS000G022082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P05AtanDown ^ 2) 3 2 q11EdgeS000G022082P05AtanH4 q11EdgeS000G022082P05AtanH3 q11EdgeS000G022082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aea8acef771bf883 : q11EdgeS000G022082P05AtanH2 = N3.frac (1223842541076409765233991111764897260947131307896057800959096641537726337813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanH2_exact : hsum (-q11EdgeS000G022082P05AtanDown ^ 2) 2 4 = q11EdgeS000G022082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge8 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (-805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P05AtanH2 = N3.frac (1223842541076409765233991111764897260947131307896057800959096641537726337813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aea8acef771bf883
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P05AtanH3 = N3.frac (144613715622052505955668491159080188334806036810719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77086fd1381a714b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-805559572970064992689 : Int) * (144613715622052505955668491159080188334806036810719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-116494963002115033446811249989054104263006527749227403835291191611833391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH3) = N3.frac (-116494963002115033446811249989054104263006527749227403835291191611833391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-116494963002115033446811249989054104263006527749227403835291191611833391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223842541076409765233991111764897260947131307896057800959096641537726337813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH3)) = N3.frac (1223842541076409765233991111764897260947131307896057800959096641537726337813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223842541076409765233991111764897260947131307896057800959096641537726337813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223842541076409765233991111764897260947131307896057800959096641537726337813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH3)) = q11EdgeS000G022082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P05AtanDown ^ 2) 2 3 q11EdgeS000G022082P05AtanH3 q11EdgeS000G022082P05AtanH2 q11EdgeS000G022082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2f1a519f6dab0ea : q11EdgeS000G022082P05AtanH1 = N3.frac (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanH1_exact : hsum (-q11EdgeS000G022082P05AtanDown ^ 2) 1 5 = q11EdgeS000G022082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge8 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (-805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P05AtanH1 = N3.frac (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2f1a519f6dab0ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P05AtanH2 = N3.frac (1223842541076409765233991111764897260947131307896057800959096641537726337813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aea8acef771bf883
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-805559572970064992689 : Int) * (1223842541076409765233991111764897260947131307896057800959096641537726337813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-985878074772111875440288980947214596361049454344063600037583398723075751303106649644250589249157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH2) = N3.frac (-985878074772111875440288980947214596361049454344063600037583398723075751303106649644250589249157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-985878074772111875440288980947214596361049454344063600037583398723075751303106649644250589249157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH2)) = N3.frac (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH2)) = q11EdgeS000G022082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P05AtanDown ^ 2) 1 4 q11EdgeS000G022082P05AtanH2 q11EdgeS000G022082P05AtanH1 q11EdgeS000G022082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7097f97036f26f1 : q11EdgeS000G022082P05AtanH0 = N3.frac (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanH0_exact : hsum (-q11EdgeS000G022082P05AtanDown ^ 2) 0 6 = q11EdgeS000G022082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge8 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (-805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P05AtanH0 = N3.frac (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7097f97036f26f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P05AtanH1 = N3.frac (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2f1a519f6dab0ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-805559572970064992689 : Int) * (2466079148413879033290809781644885477769762673867589885688795473635940707525336728626876959822496123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1986573665706665923994123389610647179903461051489318393237623680752457407033352548961750412388965747854651604295725844747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH1) = N3.frac (-1986573665706665923994123389610647179903461051489318393237623680752457407033352548961750412388965747854651604295725844747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1986573665706665923994123389610647179903461051489318393237623680752457407033352548961750412388965747854651604295725844747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH1)) = N3.frac (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P05AtanDown ^ 2)) * q11EdgeS000G022082P05AtanH1)) = q11EdgeS000G022082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P05AtanDown ^ 2) 0 5 q11EdgeS000G022082P05AtanH1 q11EdgeS000G022082P05AtanH0 q11EdgeS000G022082P05AtanH1_exact hBridge33
theorem q11EdgeS000G022082P05AtanP0_exact : (q11EdgeS000G022082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e35708133fc6cb46 : q11EdgeS000G022082P05AtanP1 = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanP1_exact : (q11EdgeS000G022082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P05AtanP1 = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e35708133fc6cb46
  have hBridge2 : q11EdgeS000G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge10 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (805559572970064992689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05AtanP0 * (q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805559572970064992689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (805559572970064992689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P05AtanP0 * (q11EdgeS000G022082P05AtanDown ^ 2)) = q11EdgeS000G022082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05AtanDown ^ 2) 0 q11EdgeS000G022082P05AtanP0 q11EdgeS000G022082P05AtanP1 q11EdgeS000G022082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1f84fe86596d9ef7 : q11EdgeS000G022082P05AtanP2 = N3.frac (648926225603713465586494028256709623450721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanP2_exact : (q11EdgeS000G022082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P05AtanP2 = N3.frac (648926225603713465586494028256709623450721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f84fe86596d9ef7
  have hBridge2 : q11EdgeS000G022082P05AtanP1 = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e35708133fc6cb46
  have hBridge3 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge10 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (805559572970064992689 : Int) * (805559572970064992689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (648926225603713465586494028256709623450721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05AtanP1 * (q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (648926225603713465586494028256709623450721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648926225603713465586494028256709623450721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (648926225603713465586494028256709623450721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P05AtanP1 * (q11EdgeS000G022082P05AtanDown ^ 2)) = q11EdgeS000G022082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05AtanDown ^ 2) 1 q11EdgeS000G022082P05AtanP1 q11EdgeS000G022082P05AtanP2 q11EdgeS000G022082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00f846eeaffb2993 : q11EdgeS000G022082P05AtanP3 = N3.frac (522748733186403475244459525988444093013231152139331609816778769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanP3_exact : (q11EdgeS000G022082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P05AtanP3 = N3.frac (522748733186403475244459525988444093013231152139331609816778769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00f846eeaffb2993
  have hBridge2 : q11EdgeS000G022082P05AtanP2 = N3.frac (648926225603713465586494028256709623450721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f84fe86596d9ef7
  have hBridge3 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge10 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (648926225603713465586494028256709623450721 : Int) * (805559572970064992689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (522748733186403475244459525988444093013231152139331609816778769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05AtanP2 * (q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (522748733186403475244459525988444093013231152139331609816778769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (522748733186403475244459525988444093013231152139331609816778769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (522748733186403475244459525988444093013231152139331609816778769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P05AtanP2 * (q11EdgeS000G022082P05AtanDown ^ 2)) = q11EdgeS000G022082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05AtanDown ^ 2) 2 q11EdgeS000G022082P05AtanP2 q11EdgeS000G022082P05AtanP3 q11EdgeS000G022082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed97ad1d4f9b26e0 : q11EdgeS000G022082P05AtanP4 = N3.frac (421105246276281625773891910013794723079403101841792169550383068360586965179515419841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanP4_exact : (q11EdgeS000G022082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P05AtanP4 = N3.frac (421105246276281625773891910013794723079403101841792169550383068360586965179515419841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed97ad1d4f9b26e0
  have hBridge2 : q11EdgeS000G022082P05AtanP3 = N3.frac (522748733186403475244459525988444093013231152139331609816778769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00f846eeaffb2993
  have hBridge3 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge10 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (522748733186403475244459525988444093013231152139331609816778769 : Int) * (805559572970064992689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (421105246276281625773891910013794723079403101841792169550383068360586965179515419841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05AtanP3 * (q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (421105246276281625773891910013794723079403101841792169550383068360586965179515419841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (421105246276281625773891910013794723079403101841792169550383068360586965179515419841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (421105246276281625773891910013794723079403101841792169550383068360586965179515419841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P05AtanP3 * (q11EdgeS000G022082P05AtanDown ^ 2)) = q11EdgeS000G022082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05AtanDown ^ 2) 3 q11EdgeS000G022082P05AtanP3 q11EdgeS000G022082P05AtanP4 q11EdgeS000G022082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87cc78b3e7d156ac : q11EdgeS000G022082P05AtanP5 = N3.frac (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanP5_exact : (q11EdgeS000G022082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P05AtanP5 = N3.frac (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87cc78b3e7d156ac
  have hBridge2 : q11EdgeS000G022082P05AtanP4 = N3.frac (421105246276281625773891910013794723079403101841792169550383068360586965179515419841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed97ad1d4f9b26e0
  have hBridge3 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge10 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (421105246276281625773891910013794723079403101841792169550383068360586965179515419841 : Int) * (805559572970064992689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05AtanP4 * (q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P05AtanP4 * (q11EdgeS000G022082P05AtanDown ^ 2)) = q11EdgeS000G022082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05AtanDown ^ 2) 4 q11EdgeS000G022082P05AtanP4 q11EdgeS000G022082P05AtanP5 q11EdgeS000G022082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_76a3536a2fa5877e : q11EdgeS000G022082P05AtanP6 = N3.frac (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanP6_exact : (q11EdgeS000G022082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P05AtanP6 = N3.frac (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76a3536a2fa5877e
  have hBridge2 : q11EdgeS000G022082P05AtanP5 = N3.frac (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87cc78b3e7d156ac
  have hBridge3 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28382381383 : Int) * (28382381383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (805559572970064992689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P05AtanDown ^ 2) = (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanDown) := pow_two q11EdgeS000G022082P05AtanDown
  have hBridge10 : (q11EdgeS000G022082P05AtanDown ^ 2) = N3.frac (805559572970064992689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339225362365775477860181215585430480874310508668314461370600060374150976965151526367131591372622430542449 : Int) * (805559572970064992689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P05AtanP5 * (q11EdgeS000G022082P05AtanDown ^ 2)) = N3.frac (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P05AtanP5 * (q11EdgeS000G022082P05AtanDown ^ 2)) = q11EdgeS000G022082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P05AtanDown ^ 2) 5 q11EdgeS000G022082P05AtanP5 q11EdgeS000G022082P05AtanP6 q11EdgeS000G022082P05AtanP5_exact hBridge19
def q11EdgeS000G022082P05AtanSeries : QI := ⟨((3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Rat) / (45045 * 2 ^ 520)), ((3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G022082P05AtanShifted : QI := ⟨((3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Rat) / (45045 * 2 ^ 520)), ((3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G022082P05AtanPositive : QI := ⟨((4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G022082P05AtanValue : QI := ⟨((1698732746411 : Rat) / 1099511627776), ((1698732746413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a3d373f2e7ee9de7 : q11EdgeS000G022082P05AtanSeries.lo = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ea2711ec8df61c6 : q11EdgeS000G022082P05AtanSeries.hi = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanSeries_exact : atser q11EdgeS000G022082P05AtanRatio = q11EdgeS000G022082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P05AtanRatio q11EdgeS000G022082P05AtanDown q11EdgeS000G022082P05AtanUp q11EdgeS000G022082P05AtanH0 q11EdgeS000G022082P05AtanP6 q11EdgeS000G022082P05AtanSeries
    q11EdgeS000G022082P05AtanDown_exact q11EdgeS000G022082P05AtanUp_exact q11EdgeS000G022082P05AtanH0_exact q11EdgeS000G022082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P05AtanDown = N3.frac (28382381383) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082P05AtanUp = N3.frac (3547797673) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G022082P05AtanH0 = N3.frac (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7097f97036f26f1
  have hBridge7 : q11EdgeS000G022082P05AtanP6 = N3.frac (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76a3536a2fa5877e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28382381383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28382381383 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28382381383 : Int) * (8945509253905431597233765807600825497372527111101770153564997046732591552881321386842759398703288620177549839281274338703093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (253894855309499741807907588956631629492057728893797653824888223259633087469841876138365675506104493274203048712971482891322303127717619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanH0) = N3.frac (253894855309499741807907588956631629492057728893797653824888223259633087469841876138365675506104493274203048712971482891322303127717619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28382381383 : Int) * (273266238047989650056422420543691279869959511442205465382355457113599341353823048569735162446917315580158857830746199489155361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7755946587375707704338088608423060119880581498521027881129016502669476862161809309601956051873866743462636610677914697379007228441044263 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanP6) = N3.frac (7755946587375707704338088608423060119880581498521027881129016502669476862161809309601956051873866743462636610677914697379007228441044263) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7755946587375707704338088608423060119880581498521027881129016502669476862161809309601956051873866743462636610677914697379007228441044263 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7755946587375707704338088608423060119880581498521027881129016502669476862161809309601956051873866743462636610677914697379007228441044263 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanP6) / (13 : Rat)) = N3.frac (7755946587375707704338088608423060119880581498521027881129016502669476862161809309601956051873866743462636610677914697379007228441044263) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((253894855309499741807907588956631629492057728893797653824888223259633087469841876138365675506104493274203048712971482891322303127717619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7755946587375707704338088608423060119880581498521027881129016502669476862161809309601956051873866743462636610677914697379007228441044263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanH0) - ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanP6) / (13 : Rat))) = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((253894855309499741807907588956631629492057728893797653824888223259633087469841876138365675506104493274203048712971482891322303127717619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7755946587375707704338088608423060119880581498521027881129016502669476862161809309601956051873866743462636610677914697379007228441044263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3990220598662670569970529571496937423956337855053176835792719305318124237218737799587956524344845452074039863834020930435377469436087483318961253308113921465567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanH0) + ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanP6) / (13 : Rat))) = N3.frac (3990220598662670569970529571496937423956337855053176835792719305318124237218737799587956524344845452074039863834020930435377469436087483318961253308113921465567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3547797673 : Int) * 1099511627776 - (28382381383 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G022082P05AtanUp - q11EdgeS000G022082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3990220598662670569970529571496937423956337855053176835792719305318124237218737799587956524344845452074039863834020930435377469436087483318961253308113921465567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanH0) + ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P05AtanUp - q11EdgeS000G022082P05AtanDown)) = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P05AtanSeries.lo = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d373f2e7ee9de7
  have hBridge52 : q11EdgeS000G022082P05AtanSeries.hi = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ea2711ec8df61c6
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanH0) - ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanP6) / (13 : Rat))) = q11EdgeS000G022082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanH0) + ((q11EdgeS000G022082P05AtanDown * q11EdgeS000G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P05AtanUp - q11EdgeS000G022082P05AtanDown)) = q11EdgeS000G022082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_64e9249466a86f46 : q11EdgeS000G022082P05AtanShifted.lo = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_763127f6735d07c0 : q11EdgeS000G022082P05AtanShifted.hi = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanShifted_exact : atanS q11EdgeS000G022082P05AtanReduced = q11EdgeS000G022082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P05AtanReduced q11EdgeS000G022082P05AtanRatio q11EdgeS000G022082P05AtanIndex q11EdgeS000G022082P05AtanSeries q11EdgeS000G022082P05AtanShifted
    q11EdgeS000G022082P05AtanIndex_exact q11EdgeS000G022082P05AtanRatio_exact q11EdgeS000G022082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P05AtanSeries.lo = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d373f2e7ee9de7
  have hBridge5 : q11EdgeS000G022082P05AtanSeries.hi = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ea2711ec8df61c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P05AtanSeries.lo) = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P05AtanSeries.hi) = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P05AtanShifted.lo = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64e9249466a86f46
  have hBridge17 : q11EdgeS000G022082P05AtanShifted.hi = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_763127f6735d07c0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P05AtanSeries.lo) = q11EdgeS000G022082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P05AtanSeries.hi) = q11EdgeS000G022082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_be73d1f67384c19f : q11EdgeS000G022082P05AtanPositive.lo = N3.frac (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce7c12b75421e25a : q11EdgeS000G022082P05AtanPositive.hi = N3.frac (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P05AtanPositive_exact : atanP q11EdgeS000G022082P05AtanMagnitude = q11EdgeS000G022082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P05AtanMagnitude q11EdgeS000G022082P05AtanReduced q11EdgeS000G022082P05AtanShifted q11EdgeS000G022082P05AtanPositive
    q11EdgeS000G022082P05AtanReduced_exact q11EdgeS000G022082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P05AtanMagnitude = N3.frac (3827736551558805878933) (98807757825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98807757825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98807757824999999999 rfl
  have hInt7 : (1 : Int) * 98807757825000000000 < (3827736551558805878933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3728928793733805878932 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P05AtanShifted.lo = N3.frac (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64e9249466a86f46
  have hBridge24 : q11EdgeS000G022082P05AtanShifted.hi = N3.frac (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_763127f6735d07c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3990220598803289733419513441559521471172371031295622439129062930808574962465062669563092866703164640486534859674915334547741230764412937383434794119735762443487 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P05AtanShifted.hi) = N3.frac (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3990220598662670569916780861646423769565274900996805029161946875533373514002513715224457049690064113558498308394535033903181397724089534466124733215017484722977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P05AtanShifted.lo) = N3.frac (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P05AtanPositive.lo = N3.frac (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be73d1f67384c19f
  have hBridge46 : q11EdgeS000G022082P05AtanPositive.hi = N3.frac (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce7c12b75421e25a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P05AtanShifted.hi) = q11EdgeS000G022082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P05AtanShifted.lo) = q11EdgeS000G022082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P05AtanValue_exact : atanI q11EdgeS000G022082P05AtanArgument = q11EdgeS000G022082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P05AtanArgument q11EdgeS000G022082P05AtanMagnitude q11EdgeS000G022082P05AtanPositive q11EdgeS000G022082P05AtanValue
    q11EdgeS000G022082P05AtanMagnitude_exact q11EdgeS000G022082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P05AtanArgument = N3.frac (3827736551558805878933) (98807757825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98807757825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98807757824999999999 rfl
  have hInt7 : (0 : Int) * 98807757825000000000 ≤ (3827736551558805878933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827736551558805878933 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P05AtanPositive.lo = N3.frac (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be73d1f67384c19f
  have hBridge10 : q11EdgeS000G022082P05AtanPositive.hi = N3.frac (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce7c12b75421e25a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698732746411 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2285347827579745184432740186745081847355629303908629258507202980801568157611651492368135658234509805241715788010787636832985815910842207962179861497908967360112748749737951232 rfl
  have hInt13 : (4556167177654622088527943460040404492427062957605728450479666318491403333438848772645838223179824946484344511705404905866532590246861028277445939139227784619493511808978030557 : Int) * 1099511627776 < ((1698732746411 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 663649771073889026262142411126902228876343515371567810338294212716238779569319814126202367941897249935518025719731231139218010511345942639563809007359871039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P05AtanPositive.lo) = N3.frac (1698732746411) 1099511627776 := root129_rdn_cert (1698732746411 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698732746413 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2285347844919223078052846785176402975905116000724846420699485246786958648786485900788149284021654862415984149679123192221540937903073653382532904933181089465878453218101428223 rfl
  have hInt17 : (4556167177657304186235230191882723141492757679476825458300689693773931055394681882895093743022992615191194340402883550270313348416166763694678747457906380510909174436406718499 : Int) * 1099511627776 ≤ (1698732746413 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 663649753734411132642035812695581100326856818555350648146011946730848288394485405706188742154752192761249664051395675750662888519114497219210765572087748934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G022082P05AtanPositive.hi) = N3.frac (1698732746413) 1099511627776 := root129_rup_cert (1698732746413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P05AtanValue.lo = N3.frac (1698732746411) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082P05AtanValue.hi = N3.frac (1698732746413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698732746411 : Int) * 1099511627776 = (1698732746411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P05AtanPositive.lo) = q11EdgeS000G022082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698732746413 : Int) * 1099511627776 = (1698732746413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P05AtanPositive.hi) = q11EdgeS000G022082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P05 : EV := ⟨⟨((-898866446123 : Rat) / 1099511627776), ((-898866446121 : Rat) / 1099511627776)⟩, ⟨((14637872173 : Rat) / 34359738368), ((468411909537 : Rat) / 1099511627776)⟩, ⟨((1698732746411 : Rat) / 1099511627776), ((1698732746413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082P05AtU_exact : edge q11EdgeS000G022082P05U q11EdgeS000G022082Y = q11EdgeS000G022082P05 := by
  refine q11Edge082_exact q11EdgeS000G022082P05U q11EdgeS000G022082Y q11EdgeS000G022082P05LogArgument q11EdgeS000G022082P05AtanArgument q11EdgeS000G022082P05LogValue q11EdgeS000G022082P05AtanValue q11EdgeS000G022082P05
    q11EdgeS000G022082P05LogArgument_exact q11EdgeS000G022082P05AtanArgument_exact q11EdgeS000G022082P05LogValue_exact q11EdgeS000G022082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P05U = N3.frac (3827736551558805878933) (2500744682443615022500) := rfl
  have hBridge5 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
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
  have hInt17 : 0 < (2500744682443615022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500744682443615022499 rfl
  have hInt18 : (0 : Int) * 2500744682443615022500 ≤ (3827736551558805878933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827736551558805878933 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P05LogValue.lo = N3.frac (14637872173) (17179869184) := rfl
  have hBridge25 : q11EdgeS000G022082P05LogValue.hi = N3.frac (468411909537) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (14637872173 : Int) * (34359738368 : Int) = (14637872173 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.lo) = N3.frac (14637872173) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (468411909537 : Int) * (1099511627776 : Int) = (468411909537 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.hi) = N3.frac (468411909537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P05AtanValue.lo = N3.frac (1698732746411) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082P05AtanValue.hi = N3.frac (1698732746413) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((14637872173 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-19721866195 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.lo) - (1 : Rat)) = N3.frac (-19721866195) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17184986602785971017042886656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827736551558805878933 : Int) * (-19721866195 : Int) * (17184986602785971017042886656000 : Int) = (-15098021619910697643659199073987 : Int) * 2500744682443615022500 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.lo) - (1 : Rat))) = N3.frac (-15098021619910697643659199073987) (17184986602785971017042886656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1698732746411 : Int) * (8592493301392985508521443328 : Int) = (524524918177422580987734375 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.lo) = N3.frac (524524918177422580987734375) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17184986602785971017042886656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17184986602785971017042886656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15098021619910697643659199073987 : Int) * 8592493301392985508521443328 + (524524918177422580987734375 : Int) * 17184986602785971017042886656000) * (17184986602785971017042886656000 : Int) = (-14048971783555852481683730323987 : Int) * 17184986602785971017042886656000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.lo)) = N3.frac (-14048971783555852481683730323987) (17184986602785971017042886656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((468411909537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631099718239 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.hi) - (1 : Rat)) = N3.frac (-631099718239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3827736551558805878933 : Int) * (-631099718239 : Int) * (2749597856445755362726861864960000 : Int) = (-2415683459181883886433913045958987 : Int) * 2500744682443615022500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2415683459181883886433913045958987) (2749597856445755362726861864960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1698732746413 : Int) * (8592493301392985508521443328 : Int) = (524524918178040129474140625 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.hi) = N3.frac (524524918178040129474140625) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2415683459181883886433913045958987 : Int) * 8592493301392985508521443328 + (524524918178040129474140625 : Int) * 2749597856445755362726861864960000) * (2749597856445755362726861864960000 : Int) = (-2247835485364911045002188045958987 : Int) * 2749597856445755362726861864960000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.hi)) = N3.frac (-2247835485364911045002188045958987) (2749597856445755362726861864960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17184986602785971017042886656000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-898866446123 : Int) * 17184986602785971017042886656000 ≤ (-14048971783555852481683730323987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1003507343611839413061406425088 rfl
  have hInt80 : (-14048971783555852481683730323987 : Int) * 1099511627776 < ((-898866446123 : Int)+1) * 17184986602785971017042886656000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16181479259174131603981480230911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.lo))) = N3.frac (-898866446123) 1099511627776 := root129_rdn_cert (-898866446123 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749597856445755362726861864960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-898866446121 : Int)-1) * 2749597856445755362726861864960000 < (-2247835485364911045002188045958987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836884722320379648189784379097087 rfl
  have hInt84 : (-2247835485364911045002188045958987 : Int) * 1099511627776 ≤ (-898866446121 : Int) * 2749597856445755362726861864960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 912713134125375714537077485862912 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.hi))) = N3.frac (-898866446121) 1099511627776 := root129_rup_cert (-898866446121 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P05.g.lo = N3.frac (-898866446123) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-898866446123 : Int) * 1099511627776 = (-898866446123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.lo))) = q11EdgeS000G022082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P05.g.hi = N3.frac (-898866446121) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-898866446121 : Int) * 1099511627776 = (-898866446121 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P05AtanValue.hi))) = q11EdgeS000G022082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P05.l.lo = N3.frac (14637872173) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14637872173 : Int) * 34359738368 = (14637872173 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.lo) = q11EdgeS000G022082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P05.l.hi = N3.frac (468411909537) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (468411909537 : Int) * 1099511627776 = (468411909537 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P05LogValue.hi) = q11EdgeS000G022082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P05.a.lo = N3.frac (1698732746411) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698732746411 : Int) * 1099511627776 = (1698732746411 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082P05AtanValue.lo = q11EdgeS000G022082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P05.a.hi = N3.frac (1698732746413) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698732746413 : Int) * 1099511627776 = (1698732746413 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082P05AtanValue.hi = q11EdgeS000G022082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P05_exact : edge (q11EdgeS000G022082X - pinnedEdge 5) q11EdgeS000G022082Y = q11EdgeS000G022082P05 := by
  rw [q11EdgeS000G022082P05U_exact]
  exact q11EdgeS000G022082P05AtU_exact

end Li2Lean.P0.Q11Data
end
