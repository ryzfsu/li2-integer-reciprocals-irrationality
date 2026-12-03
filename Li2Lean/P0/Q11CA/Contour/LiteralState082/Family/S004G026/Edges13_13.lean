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
def q11EdgeS004G026082F04U : Rat := ((38948536082193683046781 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082F04LogArgument : Rat := ((1543611246601090493404402958026694371034461961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082F04AtanArgument : Rat := ((38948536082193683046781 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082F04U_exact : q11EdgeS004G026082X + frequencyEdge 4 = q11EdgeS004G026082F04U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 2 + (9 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (38948536082193683046781 : Int) * 6015342333485144845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G026082X + frequencyEdge 4) = N3.frac (38948536082193683046781) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082F04U = N3.frac (38948536082193683046781) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38948536082193683046781 : Int) * 6015342333485144845000 = (38948536082193683046781 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X + frequencyEdge 4) = q11EdgeS004G026082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082F04LogArgument_exact : q11EdgeS004G026082F04U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082F04LogArgument := by
  have hBridge1 : q11EdgeS004G026082F04U = N3.frac (38948536082193683046781) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38948536082193683046781 : Int) * (38948536082193683046781 : Int) * (36184343389018507536765812290630074025000000 : Int) = (1516988462945943252996080458026694371034461961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082F04U * q11EdgeS004G026082F04U) = N3.frac (1516988462945943252996080458026694371034461961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04U ^ 2) = (q11EdgeS004G026082F04U * q11EdgeS004G026082F04U) := pow_two q11EdgeS004G026082F04U
  have hBridge8 : (q11EdgeS004G026082F04U ^ 2) = N3.frac (1516988462945943252996080458026694371034461961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1516988462945943252996080458026694371034461961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (1543611246601090493404402958026694371034461961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082F04U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (1543611246601090493404402958026694371034461961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082F04LogArgument = N3.frac (1543611246601090493404402958026694371034461961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1543611246601090493404402958026694371034461961 : Int) * 36184343389018507536765812290630074025000000 = (1543611246601090493404402958026694371034461961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082F04U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082F04AtanArgument_exact : q11EdgeS004G026082F04U / q11EdgeS004G026082Y = q11EdgeS004G026082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G026082F04U = N3.frac (38948536082193683046781) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38948536082193683046781 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (38948536082193683046781 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082F04U / q11EdgeS004G026082Y) = N3.frac (38948536082193683046781) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082F04AtanArgument = N3.frac (38948536082193683046781) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38948536082193683046781 : Int) * 5159727091150000000000 = (38948536082193683046781 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082F04U / q11EdgeS004G026082Y) = q11EdgeS004G026082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082F04LogK : Int := 5
def q11EdgeS004G026082F04LogDown : Rat := ((91610890249 : Rat) / 68719476736)
def q11EdgeS004G026082F04LogUp : Rat := ((1465774243985 : Rat) / 1099511627776)
def q11EdgeS004G026082F04LogY : Rat := ((22891413513 : Rat) / 160330366985)
theorem q11EdgeS004G026082F04LogK_exact : logRed q11EdgeS004G026082F04LogArgument = q11EdgeS004G026082F04LogK := by
  have hBridge1 : q11EdgeS004G026082F04LogArgument = N3.frac (1543611246601090493404402958026694371034461961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12103448872924140082808116161771806334003641 : Int) * 1543611246601090493404402958026694371034461961 + (-516328833220642516403542181852423232614922618 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082F04LogArgument.num = (1543611246601090493404402958026694371034461961 : Int) ∧ q11EdgeS004G026082F04LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (12103448872924140082808116161771806334003641) (-516328833220642516403542181852423232614922618) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1543611246601090493404402958026694371034461961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1543611246601090493404402958026694371034461961 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1543611246601090493404402958026694371034461961 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2315797976897184482353011986600324737600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1543611246601090493404402958026694371034461961 : Int) * 1 * (2315797976897184482353011986600324737600000000 : Int) = (1543611246601090493404402958026694371034461961 : Int) * 36184343389018507536765812290630074025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082F04LogArgument / pow2z (6 : Int)) = N3.frac (1543611246601090493404402958026694371034461961) (2315797976897184482353011986600324737600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2315797976897184482353011986600324737600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2315797976897184482353011986600324737599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1543611246601090493404402958026694371034461961 : Int) * 3 ≤ (4 : Int) * 2315797976897184482353011986600324737600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4632358167785466449198839072321215837296614117 rfl
  have hBridge42 : (q11EdgeS004G026082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2315797976897184482353011986600324737600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2315797976897184482353011986600324737599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1543611246601090493404402958026694371034461961 : Int) * 3 < (2 : Int) * 2315797976897184482353011986600324737600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762213991097484492815099120566362096614116 rfl
  have hBridge46 : (q11EdgeS004G026082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G026082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1543611246601090493404402958026694371034461961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G026082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G026082F04LogDown_exact : rdn (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK) = q11EdgeS004G026082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogArgument = N3.frac (1543611246601090493404402958026694371034461961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1157898988448592241176505993300162368800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1543611246601090493404402958026694371034461961 : Int) * 1 * (1157898988448592241176505993300162368800000000 : Int) = (1543611246601090493404402958026694371034461961 : Int) * 36184343389018507536765812290630074025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK) = N3.frac (1543611246601090493404402958026694371034461961) (1157898988448592241176505993300162368800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1157898988448592241176505993300162368800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465774243984 : Int) * 1157898988448592241176505993300162368800000000 ≤ (1543611246601090493404402958026694371034461961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631914380172821193169667444291186432263028736 rfl
  have hInt18 : (1543611246601090493404402958026694371034461961 : Int) * 1099511627776 < ((1465774243984 : Int)+1) * 1157898988448592241176505993300162368800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525984608275771048006838549008975936536971263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK)) = N3.frac (1465774243984) 1099511627776 := root129_rdn_cert (1465774243984 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F04LogDown = N3.frac (91610890249) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465774243984 : Int) * 68719476736 = (91610890249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK)) = q11EdgeS004G026082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F04LogUp_exact : rup (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK) = q11EdgeS004G026082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogArgument = N3.frac (1543611246601090493404402958026694371034461961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1157898988448592241176505993300162368800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1543611246601090493404402958026694371034461961 : Int) * 1 * (1157898988448592241176505993300162368800000000 : Int) = (1543611246601090493404402958026694371034461961 : Int) * 36184343389018507536765812290630074025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK) = N3.frac (1543611246601090493404402958026694371034461961) (1157898988448592241176505993300162368800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1157898988448592241176505993300162368800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465774243985 : Int)-1) * 1157898988448592241176505993300162368800000000 < (1543611246601090493404402958026694371034461961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631914380172821193169667444291186432263028735 rfl
  have hInt18 : (1543611246601090493404402958026694371034461961 : Int) * 1099511627776 ≤ (1465774243985 : Int) * 1157898988448592241176505993300162368800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525984608275771048006838549008975936536971264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK)) = N3.frac (1465774243985) 1099511627776 := root129_rup_cert (1465774243985 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F04LogUp = N3.frac (1465774243985) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465774243985 : Int) * 1099511627776 = (1465774243985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082F04LogArgument / pow2z q11EdgeS004G026082F04LogK)) = q11EdgeS004G026082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F04LogY_exact : logCoordinate q11EdgeS004G026082F04LogDown = q11EdgeS004G026082F04LogY := by
  have hBridge1 : q11EdgeS004G026082F04LogDown = N3.frac (91610890249) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91610890249 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (22891413513 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082F04LogDown - (1 : Rat)) = N3.frac (22891413513) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91610890249 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (160330366985 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082F04LogDown + (1 : Rat)) = N3.frac (160330366985) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22891413513 : Int) * 68719476736 * (160330366985 : Int) = (22891413513 : Int) * 68719476736 * (160330366985 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082F04LogDown - (1 : Rat)) / (q11EdgeS004G026082F04LogDown + (1 : Rat))) = N3.frac (22891413513) (160330366985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082F04LogDown = ((q11EdgeS004G026082F04LogDown - (1 : Rat)) / (q11EdgeS004G026082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082F04LogDown = N3.frac (22891413513) (160330366985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt23 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22891413513 : Int) * 160330366985 = (22891413513 : Int) * 160330366985 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082F04LogDown = q11EdgeS004G026082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082F04LogH0 : Rat := ((870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868 : Rat) / 864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125)
def q11EdgeS004G026082F04LogH1 : Rat := ((34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741 : Rat) / 100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375)
def q11EdgeS004G026082F04LogH2 : Rat := ((265456879380791130478506531956257365822015023051291958490073202021088 : Rat) / 1307932842083083486819534244007191952963024793177593346110305183328125)
def q11EdgeS004G026082F04LogH3 : Rat := ((7385852650032672147213306324884638879122303127 : Rat) / 50880793042680175498668181781827836445057398125)
def q11EdgeS004G026082F04LogH4 : Rat := ((287480243666600988902996 : Rat) / 2544876831176933021032275)
def q11EdgeS004G026082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F04LogP1 : Rat := ((524016812623159001169 : Rat) / 25705826577544777990225)
def q11EdgeS004G026082F04LogP2 : Rat := ((274593619911734930711694447193945743366561 : Rat) / 660789520034807474008677685478283590195550625)
def q11EdgeS004G026082F04LogP3 : Rat := ((143891673472802545692159784700860728160818286883817360194509809 : Rat) / 16986140806273811517136808363729765622896425885423290209224742640625)
def q11EdgeS004G026082F04LogP4 : Rat := ((75401656096230350216937431634238187615369080819432941535612049743541940134012966721 : Rat) / 436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625)
def q11EdgeS004G026082F04LogP5 : Rat := ((39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849 : Rat) / 11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625)
def q11EdgeS004G026082F04LogP6 : Rat := ((20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481 : Rat) / 288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625)
theorem q11EdgeS004G026082F04LogH6_exact : hsum (q11EdgeS004G026082F04LogY ^ 2) 6 0 = q11EdgeS004G026082F04LogH6 := by
  have hBridge1 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt2 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge6 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge8 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082F04LogH5_exact : hsum (q11EdgeS004G026082F04LogY ^ 2) 5 1 = q11EdgeS004G026082F04LogH5 := by
  have hBridge1 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt2 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge6 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge8 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524016812623159001169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25705826577544777990225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH6)) = q11EdgeS004G026082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 5 0 q11EdgeS004G026082F04LogH6 q11EdgeS004G026082F04LogH5 q11EdgeS004G026082F04LogH6_exact hBridge32
theorem q11EdgeS004G026082F04LogH4_exact : hsum (q11EdgeS004G026082F04LogY ^ 2) 4 2 = q11EdgeS004G026082F04LogH4 := by
  have hBridge1 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt2 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge6 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge8 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogH4 = N3.frac (287480243666600988902996) (2544876831176933021032275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282764092352992557892475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524016812623159001169 : Int) * (1 : Int) * (282764092352992557892475 : Int) = (524016812623159001169 : Int) * 25705826577544777990225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH5) = N3.frac (524016812623159001169) (282764092352992557892475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282764092352992557892475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2544876831176933021032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282764092352992557892475 + (524016812623159001169 : Int) * 9) * (2544876831176933021032275 : Int) = (287480243666600988902996 : Int) * 9 * 282764092352992557892475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH5)) = N3.frac (287480243666600988902996) (2544876831176933021032275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2544876831176933021032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2544876831176933021032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287480243666600988902996 : Int) * 2544876831176933021032275 = (287480243666600988902996 : Int) * 2544876831176933021032275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH5)) = q11EdgeS004G026082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 4 1 q11EdgeS004G026082F04LogH5 q11EdgeS004G026082F04LogH4 q11EdgeS004G026082F04LogH5_exact hBridge32
theorem q11EdgeS004G026082F04LogH3_exact : hsum (q11EdgeS004G026082F04LogY ^ 2) 3 3 = q11EdgeS004G026082F04LogH3 := by
  have hBridge1 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt2 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge6 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge8 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogH3 = N3.frac (7385852650032672147213306324884638879122303127) (50880793042680175498668181781827836445057398125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F04LogH4 = N3.frac (287480243666600988902996) (2544876831176933021032275) := rfl
  have hInt19 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2544876831176933021032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7268684720382882214095454540261119492151056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524016812623159001169 : Int) * (287480243666600988902996 : Int) * (7268684720382882214095454540261119492151056875 : Int) = (16738275664255704731121683517645626710178036 : Int) * 25705826577544777990225 * 2544876831176933021032275 := rfl
  have hBridge23 : ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH4) = N3.frac (16738275664255704731121683517645626710178036) (7268684720382882214095454540261119492151056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7268684720382882214095454540261119492151056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50880793042680175498668181781827836445057398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7268684720382882214095454540261119492151056875 + (16738275664255704731121683517645626710178036 : Int) * 7) * (50880793042680175498668181781827836445057398125 : Int) = (7385852650032672147213306324884638879122303127 : Int) * 7 * 7268684720382882214095454540261119492151056875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH4)) = N3.frac (7385852650032672147213306324884638879122303127) (50880793042680175498668181781827836445057398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50880793042680175498668181781827836445057398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50880793042680175498668181781827836445057398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7385852650032672147213306324884638879122303127 : Int) * 50880793042680175498668181781827836445057398125 = (7385852650032672147213306324884638879122303127 : Int) * 50880793042680175498668181781827836445057398125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH4)) = q11EdgeS004G026082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 3 2 q11EdgeS004G026082F04LogH4 q11EdgeS004G026082F04LogH3 q11EdgeS004G026082F04LogH4_exact hBridge32
theorem q11EdgeS004G026082F04LogH2_exact : hsum (q11EdgeS004G026082F04LogY ^ 2) 2 4 = q11EdgeS004G026082F04LogH2 := by
  have hBridge1 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt2 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge6 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge8 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogH2 = N3.frac (265456879380791130478506531956257365822015023051291958490073202021088) (1307932842083083486819534244007191952963024793177593346110305183328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F04LogH3 = N3.frac (7385852650032672147213306324884638879122303127) (50880793042680175498668181781827836445057398125) := rfl
  have hInt19 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50880793042680175498668181781827836445057398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524016812623159001169 : Int) * (7385852650032672147213306324884638879122303127 : Int) * (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) = (3870310964174433114599683154818975229410064415773289268012165355463 : Int) * 25705826577544777990225 * 50880793042680175498668181781827836445057398125 := rfl
  have hBridge23 : ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH3) = N3.frac (3870310964174433114599683154818975229410064415773289268012165355463) (1307932842083083486819534244007191952963024793177593346110305183328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1307932842083083486819534244007191952963024793177593346110305183328125 + (3870310964174433114599683154818975229410064415773289268012165355463 : Int) * 5) * (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) = (265456879380791130478506531956257365822015023051291958490073202021088 : Int) * 5 * 1307932842083083486819534244007191952963024793177593346110305183328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH3)) = N3.frac (265456879380791130478506531956257365822015023051291958490073202021088) (1307932842083083486819534244007191952963024793177593346110305183328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265456879380791130478506531956257365822015023051291958490073202021088 : Int) * 1307932842083083486819534244007191952963024793177593346110305183328125 = (265456879380791130478506531956257365822015023051291958490073202021088 : Int) * 1307932842083083486819534244007191952963024793177593346110305183328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH3)) = q11EdgeS004G026082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 2 3 q11EdgeS004G026082F04LogH3 q11EdgeS004G026082F04LogH2 q11EdgeS004G026082F04LogH3_exact hBridge32
theorem q11EdgeS004G026082F04LogH1_exact : hsum (q11EdgeS004G026082F04LogY ^ 2) 1 5 = q11EdgeS004G026082F04LogH1 := by
  have hBridge1 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt2 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge6 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge8 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogH1 = N3.frac (34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741) (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F04LogH2 = N3.frac (265456879380791130478506531956257365822015023051291958490073202021088) (1307932842083083486819534244007191952963024793177593346110305183328125) := rfl
  have hInt19 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1307932842083083486819534244007191952963024793177593346110305183328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33621494813663004562654707096782109026338259409355496697904778149773277815513021114217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524016812623159001169 : Int) * (265456879380791130478506531956257365822015023051291958490073202021088 : Int) * (33621494813663004562654707096782109026338259409355496697904778149773277815513021114217578125 : Int) = (139103867822012546039596539470894591766273591480590444964760100477398316504610750154651872 : Int) * 25705826577544777990225 * 1307932842083083486819534244007191952963024793177593346110305183328125 := rfl
  have hBridge23 : ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH2) = N3.frac (139103867822012546039596539470894591766273591480590444964760100477398316504610750154651872) (33621494813663004562654707096782109026338259409355496697904778149773277815513021114217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33621494813663004562654707096782109026338259409355496697904778149773277815513021114217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33621494813663004562654707096782109026338259409355496697904778149773277815513021114217578125 + (139103867822012546039596539470894591766273591480590444964760100477398316504610750154651872 : Int) * 3) * (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 : Int) = (34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741 : Int) * 3 * 33621494813663004562654707096782109026338259409355496697904778149773277815513021114217578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH2)) = N3.frac (34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741) (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741 : Int) * 100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 = (34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741 : Int) * 100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH2)) = q11EdgeS004G026082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 1 4 q11EdgeS004G026082F04LogH2 q11EdgeS004G026082F04LogH1 q11EdgeS004G026082F04LogH2_exact hBridge32
theorem q11EdgeS004G026082F04LogH0_exact : hsum (q11EdgeS004G026082F04LogY ^ 2) 0 6 = q11EdgeS004G026082F04LogH0 := by
  have hBridge1 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt2 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge6 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge8 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F04LogH0 = N3.frac (870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868) (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F04LogH1 = N3.frac (34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741) (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375) := rfl
  have hInt19 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524016812623159001169 : Int) * (34038806417129042200773496715194792801637080183797268032799058451205472765026853364681533741 : Int) * (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) = (5945635614733563831515291064401503018387566895479964161408514177037461397006349108930819094809075053273510647743 : Int) * 25705826577544777990225 * 100864484440989013687964121290346327079014778228066490093714334449319833446539063342652734375 := rfl
  have hBridge23 : ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH1) = N3.frac (5945635614733563831515291064401503018387566895479964161408514177037461397006349108930819094809075053273510647743) (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 + (5945635614733563831515291064401503018387566895479964161408514177037461397006349108930819094809075053273510647743 : Int) * 1) * (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) = (870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868 : Int) * 1 * 864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH1)) = N3.frac (870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868) (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868 : Int) * 864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 = (870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868 : Int) * 864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F04LogY ^ 2) * q11EdgeS004G026082F04LogH1)) = q11EdgeS004G026082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 0 5 q11EdgeS004G026082F04LogH1 q11EdgeS004G026082F04LogH0 q11EdgeS004G026082F04LogH1_exact hBridge32
theorem q11EdgeS004G026082F04LogP0_exact : (q11EdgeS004G026082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F04LogP0 := by
  have hBridge1 : q11EdgeS004G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082F04LogP1_exact : (q11EdgeS004G026082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F04LogP1 := by
  have hBridge1 : q11EdgeS004G026082F04LogP1 = N3.frac (524016812623159001169) (25705826577544777990225) := rfl
  have hBridge2 : q11EdgeS004G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt4 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge8 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge10 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (524016812623159001169 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 1 * 25705826577544777990225 := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogP0 * (q11EdgeS004G026082F04LogY ^ 2)) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524016812623159001169 : Int) * 25705826577544777990225 = (524016812623159001169 : Int) * 25705826577544777990225 := rfl
  have hBridge19 : (q11EdgeS004G026082F04LogP0 * (q11EdgeS004G026082F04LogY ^ 2)) = q11EdgeS004G026082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 0 q11EdgeS004G026082F04LogP0 q11EdgeS004G026082F04LogP1 q11EdgeS004G026082F04LogP0_exact hBridge19
theorem q11EdgeS004G026082F04LogP2_exact : (q11EdgeS004G026082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F04LogP2 := by
  have hBridge1 : q11EdgeS004G026082F04LogP2 = N3.frac (274593619911734930711694447193945743366561) (660789520034807474008677685478283590195550625) := rfl
  have hBridge2 : q11EdgeS004G026082F04LogP1 = N3.frac (524016812623159001169) (25705826577544777990225) := rfl
  have hBridge3 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt4 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge8 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge10 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge9.trans hBridge8
  have hInt11 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660789520034807474008677685478283590195550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (524016812623159001169 : Int) * (524016812623159001169 : Int) * (660789520034807474008677685478283590195550625 : Int) = (274593619911734930711694447193945743366561 : Int) * 25705826577544777990225 * 25705826577544777990225 := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogP1 * (q11EdgeS004G026082F04LogY ^ 2)) = N3.frac (274593619911734930711694447193945743366561) (660789520034807474008677685478283590195550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660789520034807474008677685478283590195550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660789520034807474008677685478283590195550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274593619911734930711694447193945743366561 : Int) * 660789520034807474008677685478283590195550625 = (274593619911734930711694447193945743366561 : Int) * 660789520034807474008677685478283590195550625 := rfl
  have hBridge19 : (q11EdgeS004G026082F04LogP1 * (q11EdgeS004G026082F04LogY ^ 2)) = q11EdgeS004G026082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 1 q11EdgeS004G026082F04LogP1 q11EdgeS004G026082F04LogP2 q11EdgeS004G026082F04LogP1_exact hBridge19
theorem q11EdgeS004G026082F04LogP3_exact : (q11EdgeS004G026082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F04LogP3 := by
  have hBridge1 : q11EdgeS004G026082F04LogP3 = N3.frac (143891673472802545692159784700860728160818286883817360194509809) (16986140806273811517136808363729765622896425885423290209224742640625) := rfl
  have hBridge2 : q11EdgeS004G026082F04LogP2 = N3.frac (274593619911734930711694447193945743366561) (660789520034807474008677685478283590195550625) := rfl
  have hBridge3 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt4 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge8 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge10 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge9.trans hBridge8
  have hInt11 : (660789520034807474008677685478283590195550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16986140806273811517136808363729765622896425885423290209224742640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274593619911734930711694447193945743366561 : Int) * (524016812623159001169 : Int) * (16986140806273811517136808363729765622896425885423290209224742640625 : Int) = (143891673472802545692159784700860728160818286883817360194509809 : Int) * 660789520034807474008677685478283590195550625 * 25705826577544777990225 := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogP2 * (q11EdgeS004G026082F04LogY ^ 2)) = N3.frac (143891673472802545692159784700860728160818286883817360194509809) (16986140806273811517136808363729765622896425885423290209224742640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16986140806273811517136808363729765622896425885423290209224742640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16986140806273811517136808363729765622896425885423290209224742640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143891673472802545692159784700860728160818286883817360194509809 : Int) * 16986140806273811517136808363729765622896425885423290209224742640625 = (143891673472802545692159784700860728160818286883817360194509809 : Int) * 16986140806273811517136808363729765622896425885423290209224742640625 := rfl
  have hBridge19 : (q11EdgeS004G026082F04LogP2 * (q11EdgeS004G026082F04LogY ^ 2)) = q11EdgeS004G026082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 2 q11EdgeS004G026082F04LogP2 q11EdgeS004G026082F04LogP3 q11EdgeS004G026082F04LogP2_exact hBridge19
theorem q11EdgeS004G026082F04LogP4_exact : (q11EdgeS004G026082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F04LogP4 := by
  have hBridge1 : q11EdgeS004G026082F04LogP4 = N3.frac (75401656096230350216937431634238187615369080819432941535612049743541940134012966721) (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625) := rfl
  have hBridge2 : q11EdgeS004G026082F04LogP3 = N3.frac (143891673472802545692159784700860728160818286883817360194509809) (16986140806273811517136808363729765622896425885423290209224742640625) := rfl
  have hBridge3 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt4 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge8 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge10 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge9.trans hBridge8
  have hInt11 : (16986140806273811517136808363729765622896425885423290209224742640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143891673472802545692159784700860728160818286883817360194509809 : Int) * (524016812623159001169 : Int) * (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 : Int) = (75401656096230350216937431634238187615369080819432941535612049743541940134012966721 : Int) * 16986140806273811517136808363729765622896425885423290209224742640625 * 25705826577544777990225 := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogP3 * (q11EdgeS004G026082F04LogY ^ 2)) = N3.frac (75401656096230350216937431634238187615369080819432941535612049743541940134012966721) (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75401656096230350216937431634238187615369080819432941535612049743541940134012966721 : Int) * 436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 = (75401656096230350216937431634238187615369080819432941535612049743541940134012966721 : Int) * 436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 := rfl
  have hBridge19 : (q11EdgeS004G026082F04LogP3 * (q11EdgeS004G026082F04LogY ^ 2)) = q11EdgeS004G026082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 3 q11EdgeS004G026082F04LogP3 q11EdgeS004G026082F04LogP4 q11EdgeS004G026082F04LogP3_exact hBridge19
theorem q11EdgeS004G026082F04LogP5_exact : (q11EdgeS004G026082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F04LogP5 := by
  have hBridge1 : q11EdgeS004G026082F04LogP5 = N3.frac (39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849) (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625) := rfl
  have hBridge2 : q11EdgeS004G026082F04LogP4 = N3.frac (75401656096230350216937431634238187615369080819432941535612049743541940134012966721) (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625) := rfl
  have hBridge3 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt4 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge8 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge10 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge9.trans hBridge8
  have hInt11 : (436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75401656096230350216937431634238187615369080819432941535612049743541940134012966721 : Int) * (524016812623159001169 : Int) * (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 : Int) = (39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849 : Int) * 436642789787831228086424767490676740601795576744876580492269846100951659941727546937890625 * 25705826577544777990225 := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogP4 * (q11EdgeS004G026082F04LogY ^ 2)) = N3.frac (39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849) (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849 : Int) * 11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 = (39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849 : Int) * 11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 := rfl
  have hBridge19 : (q11EdgeS004G026082F04LogP4 * (q11EdgeS004G026082F04LogY ^ 2)) = q11EdgeS004G026082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 4 q11EdgeS004G026082F04LogP4 q11EdgeS004G026082F04LogP5 q11EdgeS004G026082F04LogP4_exact hBridge19
theorem q11EdgeS004G026082F04LogP6_exact : (q11EdgeS004G026082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F04LogP6 := by
  have hBridge1 : q11EdgeS004G026082F04LogP6 = N3.frac (20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481) (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625) := rfl
  have hBridge2 : q11EdgeS004G026082F04LogP5 = N3.frac (39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849) (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625) := rfl
  have hBridge3 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hInt4 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge8 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge10 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge9.trans hBridge8
  have hInt11 : (11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39511735494054214037738406115771237486223680270999820027997278667703843018586665609972427797552797096849 : Int) * (524016812623159001169 : Int) * (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 : Int) = (20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481 : Int) * 11224263830621329555601418491671299815716605501779691402728438564043792213029572745131975770079484032588369140625 * 25705826577544777990225 := rfl
  have hBridge15 : (q11EdgeS004G026082F04LogP5 * (q11EdgeS004G026082F04LogY ^ 2)) = N3.frac (20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481) (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481 : Int) * 288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 = (20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481 : Int) * 288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 := rfl
  have hBridge19 : (q11EdgeS004G026082F04LogP5 * (q11EdgeS004G026082F04LogY ^ 2)) = q11EdgeS004G026082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04LogY ^ 2) 5 q11EdgeS004G026082F04LogP5 q11EdgeS004G026082F04LogP6 q11EdgeS004G026082F04LogP5_exact hBridge19
def q11EdgeS004G026082F04LogPositive : QI := ⟨((4126745747989 : Rat) / 1099511627776), ((1031686437009 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082F04LogPositive_exact : logPos q11EdgeS004G026082F04LogArgument q11EdgeS004G026082F04LogK = q11EdgeS004G026082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082F04LogArgument q11EdgeS004G026082F04LogK q11EdgeS004G026082F04LogDown q11EdgeS004G026082F04LogUp q11EdgeS004G026082F04LogY q11EdgeS004G026082F04LogH0 q11EdgeS004G026082F04LogP6 q11EdgeS004G026082F04LogPositive
    q11EdgeS004G026082F04LogDown_exact q11EdgeS004G026082F04LogUp_exact q11EdgeS004G026082F04LogY_exact q11EdgeS004G026082F04LogH0_exact q11EdgeS004G026082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F04LogDown = N3.frac (91610890249) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G026082F04LogUp = N3.frac (1465774243985) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F04LogY = N3.frac (22891413513) (160330366985) := rfl
  have hBridge7 : q11EdgeS004G026082F04LogH0 = N3.frac (870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868) (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125) := rfl
  have hBridge8 : q11EdgeS004G026082F04LogP6 = N3.frac (20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481) (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (91610890249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91610890248 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (160330366985 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160330366984 rfl
  have hInt15 : (0 : Int) * 160330366985 ≤ (22891413513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22891413513 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G026082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22891413513 : Int) * (870213950572575939612824514923091588828566190532516202171498283608409461800283450484092953390929345562577934475868 : Int) * (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 : Int) = (19920427387338178951271683089008128952246879934370974056280075752849850754292065885641831824801199192639443116376513307604284 : Int) * 160330366985 * 864268314957842375781309223858690085810178623637036238010089769431372000403277101375162134296120270509304423828125 := rfl
  have hBridge21 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0) = N3.frac (19920427387338178951271683089008128952246879934370974056280075752849850754292065885641831824801199192639443116376513307604284) (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19920427387338178951271683089008128952246879934370974056280075752849850754292065885641831824801199192639443116376513307604284 : Int) * (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 : Int) = (39840854774676357902543366178016257904493759868741948112560151505699701508584131771283663649602398385278886232753026615208568 : Int) * 1 * 138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) = N3.frac (39840854774676357902543366178016257904493759868741948112560151505699701508584131771283663649602398385278886232753026615208568) (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46259957167529076309489790818431691409826560769192683368743902310268562420124217273327317912680624681156934438550993614581181089124081881103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22891413513 : Int) * (20704813694803627820149876020840150415639912184530860739036343797751320968764719132813027465946418368326639806802545797216481 : Int) * (46259957167529076309489790818431691409826560769192683368743902310268562420124217273327317912680624681156934438550993614581181089124081881103515625 : Int) = (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753 : Int) * 160330366985 * 288528979490560331604855590410421285108034961622792317272533824296407740303933398829470145821612675959764531555943245535765097900390625 := rfl
  have hBridge31 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) = N3.frac (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753) (46259957167529076309489790818431691409826560769192683368743902310268562420124217273327317912680624681156934438550993614581181089124081881103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (160330366985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22891413513 : Int) * (22891413513 : Int) * (25705826577544777990225 : Int) = (524016812623159001169 : Int) * 160330366985 * 160330366985 := rfl
  have hBridge36 : (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) = N3.frac (524016812623159001169) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G026082F04LogY ^ 2) = (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogY) := pow_two q11EdgeS004G026082F04LogY
  have hBridge38 : (q11EdgeS004G026082F04LogY ^ 2) = N3.frac (524016812623159001169) (25705826577544777990225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 25705826577544777990225 - (524016812623159001169 : Int) * 1) * (25705826577544777990225 : Int) = (25181809764921618989056 : Int) * 1 * 25705826577544777990225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2)) = N3.frac (25181809764921618989056) (25705826577544777990225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46259957167529076309489790818431691409826560769192683368743902310268562420124217273327317912680624681156934438550993614581181089124081881103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (25705826577544777990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45316941574006475106738681598083380199292600430110144983095010897633149300773972917261217071658536597230468372647259395074431963994521600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25181809764921618989056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753 : Int) * 25705826577544777990225 * (45316941574006475106738681598083380199292600430110144983095010897633149300773972917261217071658536597230468372647259395074431963994521600000000000 : Int) = (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753 : Int) * 46259957167529076309489790818431691409826560769192683368743902310268562420124217273327317912680624681156934438550993614581181089124081881103515625 * (25181809764921618989056 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))) = N3.frac (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753) (45316941574006475106738681598083380199292600430110144983095010897633149300773972917261217071658536597230468372647259395074431963994521600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45316941574006475106738681598083380199292600430110144983095010897633149300773972917261217071658536597230468372647259395074431963994521600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753 : Int) * (22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 : Int) = (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753 : Int) * 1 * 45316941574006475106738681598083380199292600430110144983095010897633149300773972917261217071658536597230468372647259395074431963994521600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2)))) = N3.frac (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753) (22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G026082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G026082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G026082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G026082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465774243985 : Int) * 68719476736 - (91610890249 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS004G026082F04LogUp - q11EdgeS004G026082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465774243984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (91610890249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1465774243984 : Int) = (1 : Int) * 1099511627776 * (91610890249 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G026082F04LogUp - q11EdgeS004G026082F04LogDown) / q11EdgeS004G026082F04LogDown) = N3.frac (1) (1465774243984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1744702250599249291609439241526210137672765116559240581849157919558876248079797957314556857258853658993373032346919486710365630613789081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((39840854774676357902543366178016257904493759868741948112560151505699701508584131771283663649602398385278886232753026615208568 : Int) * 22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 - (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753 : Int) * 138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125) * (1744702250599249291609439241526210137672765116559240581849157919558876248079797957314556857258853658993373032346919486710365630613789081600000000000 : Int) = (501632412867389500031596725017564285945740267500124559644590547527086344633944495946393388296573260585190833372248401338239324655584758234247218923 : Int) * 138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 * 22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) = N3.frac (501632412867389500031596725017564285945740267500124559644590547527086344633944495946393388296573260585190833372248401338239324655584758234247218923) (1744702250599249291609439241526210137672765116559240581849157919558876248079797957314556857258853658993373032346919486710365630613789081600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G026082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1744702250599249291609439241526210137672765116559240581849157919558876248079797957314556857258853658993373032346919486710365630613789081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((501632412867389500031596725017564285945740267500124559644590547527086344633944495946393388296573260585190833372248401338239324655584758234247218923 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1744702250599249291609439241526210137672765116559240581849157919558876248079797957314556857258853658993373032346919486710365630613789081600000000000) * (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 : Int) = (12789667270438854474167311864325291291198168825195043512353018992542861616607150636244908745442340758955314817202466518730318947586025636405466667069221303 : Int) * 1744702250599249291609439241526210137672765116559240581849157919558876248079797957314556857258853658993373032346919486710365630613789081600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) + ((q11EdgeS004G026082F04LogK : Rat) * L2.lo)) = N3.frac (12789667270438854474167311864325291291198168825195043512353018992542861616607150636244908745442340758955314817202466518730318947586025636405466667069221303) (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((39840854774676357902543366178016257904493759868741948112560151505699701508584131771283663649602398385278886232753026615208568 : Int) * 22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 + (473962451997375223763601605628734888837532052323103095087097727009958327837980942474525778636405988770663853671323506185202710949707753 : Int) * 138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125) * (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 : Int) = (100326482588075943527838501895431786642513088076220899140469684834099878918695615686688490687530046099039471128586126960724628921621195144100442577 : Int) * 138568456110698432912801583965029299239327079776128215477901498865725907596710985660126793155572817632454251129447259814453125 * 22658470787003237553369340799041690099646300215055072491547505448816574650386986458630608535829268298615234186323629697537215981997260800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) = N3.frac (100326482588075943527838501895431786642513088076220899140469684834099878918695615686688490687530046099039471128586126960724628921621195144100442577) (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465774243984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((100326482588075943527838501895431786642513088076220899140469684834099878918695615686688490687530046099039471128586126960724628921621195144100442577 : Int) * 1465774243984 + (1 : Int) * 348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000) * (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 : Int) = (100326482588314002322739566345463359771659807615386782134343946308892050098030685234059607343759713918166087885337312223451487739005151624100442577 : Int) * 348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 * 1465774243984 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) + ((q11EdgeS004G026082F04LogUp - q11EdgeS004G026082F04LogDown) / q11EdgeS004G026082F04LogDown)) = N3.frac (100326482588314002322739566345463359771659807615386782134343946308892050098030685234059607343759713918166087885337312223451487739005151624100442577) (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G026082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((100326482588314002322739566345463359771659807615386782134343946308892050098030685234059607343759713918166087885337312223451487739005151624100442577 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000) * (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 : Int) = (12789667270583738285868141196283784961843883604070903671953591276918193860289679385896664662752153842533854642086709542312320860088321724920714366512715337 : Int) * 348940450119849858321887848305242027534553023311848116369831583911775249615959591462911371451770731798674606469383897342073126122757816320000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) + ((q11EdgeS004G026082F04LogUp - q11EdgeS004G026082F04LogDown) / q11EdgeS004G026082F04LogDown)) + ((q11EdgeS004G026082F04LogK : Rat) * L2.hi)) = N3.frac (12789667270583738285868141196283784961843883604070903671953591276918193860289679385896664662752153842533854642086709542312320860088321724920714366512715337) (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4126745747989 : Int) * 3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 ≤ (12789667270438854474167311864325291291198168825195043512353018992542861616607150636244908745442340758955314817202466518730318947586025636405466667069221303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665959501540742097099063935831698550249648866707730501579257879620775851422054544751055953878015849071025671844698927523498421372705454188970130305712128 rfl
  have hInt114 : (12789667270438854474167311864325291291198168825195043512353018992542861616607150636244908745442340758955314817202466518730318947586025636405466667069221303 : Int) * 1099511627776 < ((4126745747989 : Int)+1) * 3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2741662081660916675575622082774180624892470501572036259844878682017654320608800840628937907955682703650406031957878194957684450919851345811029869694287871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) + ((q11EdgeS004G026082F04LogK : Rat) * L2.lo))) = N3.frac (4126745747989) 1099511627776 := root129_rdn_cert (4126745747989 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4126745748036 : Int)-1) * 3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 < (12789667270583738285868141196283784961843883604070903671953591276918193860289679385896664662752153842533854642086709542312320860088321724920714366512715337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3216802315834772464913540960624342014529061440410845850741302636448466039522848595223976733270140423601204929145028325533783916832869665144304786590400511 rfl
  have hInt118 : (12789667270583738285868141196283784961843883604070903671953591276918193860289679385896664662752153842533854642086709542312320860088321724920714366512715337 : Int) * 1099511627776 ≤ (4126745748036 : Int) * 3407621583201658772674686018605879175142119368279766761424136561638430172030855385379993861833698552721431703802577122481182872292556800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190819267366886307761145057981537160613057927868920910682833925189964132508006790156017128563558129120226774657548796947398955459687134855695213409599488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) + ((q11EdgeS004G026082F04LogUp - q11EdgeS004G026082F04LogDown) / q11EdgeS004G026082F04LogDown)) + ((q11EdgeS004G026082F04LogK : Rat) * L2.hi))) = N3.frac (4126745748036) 1099511627776 := root129_rup_cert (4126745748036 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G026082F04LogPositive.lo = N3.frac (4126745747989) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G026082F04LogPositive.hi = N3.frac (1031686437009) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4126745747989 : Int) * 1099511627776 = (4126745747989 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) + ((q11EdgeS004G026082F04LogK : Rat) * L2.lo))) = q11EdgeS004G026082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4126745748036 : Int) * 274877906944 = (1031686437009 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F04LogY * q11EdgeS004G026082F04LogP6) / ((1 : Rat) - (q11EdgeS004G026082F04LogY ^ 2))))) + ((q11EdgeS004G026082F04LogUp - q11EdgeS004G026082F04LogDown) / q11EdgeS004G026082F04LogDown)) + ((q11EdgeS004G026082F04LogK : Rat) * L2.hi))) = q11EdgeS004G026082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G026082F04LogValue : QI := ⟨((4126745747989 : Rat) / 1099511627776), ((1031686437009 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082F04LogValue_exact : logI q11EdgeS004G026082F04LogArgument = q11EdgeS004G026082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082F04LogArgument q11EdgeS004G026082F04LogK q11EdgeS004G026082F04LogPositive q11EdgeS004G026082F04LogValue q11EdgeS004G026082F04LogK_exact q11EdgeS004G026082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F04LogArgument = N3.frac (1543611246601090493404402958026694371034461961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (1543611246601090493404402958026694371034461961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1543611246601090493404402958026694371034461960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F04LogPositive.lo = N3.frac (4126745747989) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G026082F04LogPositive.hi = N3.frac (1031686437009) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G026082F04LogValue.lo = N3.frac (4126745747989) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G026082F04LogValue.hi = N3.frac (1031686437009) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4126745747989 : Int) * 1099511627776 = (4126745747989 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G026082F04LogPositive.lo = q11EdgeS004G026082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1031686437009 : Int) * 274877906944 = (1031686437009 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G026082F04LogPositive.hi = q11EdgeS004G026082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082F04AtanMagnitude : Rat := ((38948536082193683046781 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082F04AtanReduced : Rat := ((5159727091150000000000 : Rat) / 38948536082193683046781)
def q11EdgeS004G026082F04AtanRatio : Rat := ((-18309627717593683046781 : Rat) / 160953871419924732187124)
def q11EdgeS004G026082F04AtanDown : Rat := ((-31269282929 : Rat) / 274877906944)
def q11EdgeS004G026082F04AtanUp : Rat := ((-125077131715 : Rat) / 1099511627776)
def q11EdgeS004G026082F04AtanIndex : Nat := 1
theorem q11EdgeS004G026082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082F04AtanArgument = q11EdgeS004G026082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082F04AtanArgument = N3.frac (38948536082193683046781) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (38948536082193683046781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38948536082193683046781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082F04AtanMagnitude = N3.frac (38948536082193683046781) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38948536082193683046781 : Int) * 5159727091150000000000 = (38948536082193683046781 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082F04AtanArgument = q11EdgeS004G026082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082F04AtanMagnitude = q11EdgeS004G026082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G026082F04AtanMagnitude = N3.frac (38948536082193683046781) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (38948536082193683046781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33788808991043683046780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (38948536082193683046781 : Int) = (5159727091150000000000 : Int) * 1 * (38948536082193683046781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082F04AtanMagnitude) = N3.frac (5159727091150000000000) (38948536082193683046781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082F04AtanReduced = N3.frac (5159727091150000000000) (38948536082193683046781) := rfl
  have hInt14 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 38948536082193683046781 = (5159727091150000000000 : Int) * 38948536082193683046781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082F04AtanMagnitude) = q11EdgeS004G026082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082F04AtanIndex_exact : atIdx q11EdgeS004G026082F04AtanReduced = q11EdgeS004G026082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G026082F04AtanReduced = N3.frac (5159727091150000000000) (38948536082193683046781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (38948536082193683046781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38948536082193683046780 rfl
  have hInt12 : (1 : Int) * 38948536082193683046781 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2329280647006316953219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (38948536082193683046781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38948536082193683046780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5159727091150000000000 : Int) * 8 < (3 : Int) * 38948536082193683046781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75567791517381049140342 rfl
  have hBridge25 : q11EdgeS004G026082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G026082F04AtanIndex]
theorem q11EdgeS004G026082F04AtanRatio_exact : (q11EdgeS004G026082F04AtanReduced - (q11EdgeS004G026082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082F04AtanReduced * ((q11EdgeS004G026082F04AtanIndex : Rat) / 4)) = q11EdgeS004G026082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G026082F04AtanReduced = N3.frac (5159727091150000000000) (38948536082193683046781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G026082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G026082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155794144328774732187124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 4 - (1 : Int) * 38948536082193683046781) * (155794144328774732187124 : Int) = (-18309627717593683046781 : Int) * 38948536082193683046781 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082F04AtanReduced - ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-18309627717593683046781) (155794144328774732187124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (38948536082193683046781 : Int) = (1289931772787500000000 : Int) * 38948536082193683046781 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082F04AtanReduced * ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1289931772787500000000) (38948536082193683046781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 38948536082193683046781 + (1289931772787500000000 : Int) * 1) * (38948536082193683046781 : Int) = (40238467854981183046781 : Int) * 1 * 38948536082193683046781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082F04AtanReduced * ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40238467854981183046781) (38948536082193683046781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (155794144328774732187124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38948536082193683046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160953871419924732187124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40238467854981183046781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-18309627717593683046781 : Int) * 38948536082193683046781 * (160953871419924732187124 : Int) = (-18309627717593683046781 : Int) * 155794144328774732187124 * (40238467854981183046781 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082F04AtanReduced - ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F04AtanReduced * ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-18309627717593683046781) (160953871419924732187124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082F04AtanRatio = N3.frac (-18309627717593683046781) (160953871419924732187124) := rfl
  have hInt35 : (160953871419924732187124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (160953871419924732187124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-18309627717593683046781 : Int) * 160953871419924732187124 = (-18309627717593683046781 : Int) * 160953871419924732187124 := rfl
  have hBridge38 : ((q11EdgeS004G026082F04AtanReduced - ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F04AtanReduced * ((q11EdgeS004G026082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082F04AtanDown_exact : rdn q11EdgeS004G026082F04AtanRatio = q11EdgeS004G026082F04AtanDown := by
  have hBridge1 : q11EdgeS004G026082F04AtanRatio = N3.frac (-18309627717593683046781) (160953871419924732187124) := rfl
  have hInt2 : 0 < (160953871419924732187124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-125077131716 : Int) * 160953871419924732187124 ≤ (-18309627717593683046781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46055594033740840235728 rfl
  have hInt4 : (-18309627717593683046781 : Int) * 1099511627776 < ((-125077131716 : Int)+1) * 160953871419924732187124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114898277386183891951395 rfl
  have hBridge5 : (rdn q11EdgeS004G026082F04AtanRatio) = N3.frac (-125077131716) 1099511627776 := root129_rdn_cert (-125077131716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125077131716 : Int) * 274877906944 = (-31269282929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082F04AtanRatio) = q11EdgeS004G026082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082F04AtanUp_exact : rup q11EdgeS004G026082F04AtanRatio = q11EdgeS004G026082F04AtanUp := by
  have hBridge1 : q11EdgeS004G026082F04AtanRatio = N3.frac (-18309627717593683046781) (160953871419924732187124) := rfl
  have hInt2 : 0 < (160953871419924732187124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-125077131715 : Int)-1) * 160953871419924732187124 < (-18309627717593683046781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46055594033740840235727 rfl
  have hInt4 : (-18309627717593683046781 : Int) * 1099511627776 ≤ (-125077131715 : Int) * 160953871419924732187124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114898277386183891951396 rfl
  have hBridge5 : (rup q11EdgeS004G026082F04AtanRatio) = N3.frac (-125077131715) 1099511627776 := root129_rup_cert (-125077131715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F04AtanUp = N3.frac (-125077131715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125077131715 : Int) * 1099511627776 = (-125077131715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082F04AtanRatio) = q11EdgeS004G026082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082F04AtanH0 : Rat := ((8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G026082F04AtanH1 : Rat := ((37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G026082F04AtanH2 : Rat := ((296196280845005308271469154579903733725531076007215975454641891562837733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G026082F04AtanH3 : Rat := ((559561705185381793907340776925832984551633942655 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G026082F04AtanH4 : Rat := ((822336588491012900239127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G026082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F04AtanP1 : Rat := ((977768054893850819041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G026082F04AtanP2 : Rat := ((956030369170904468599018719128266528159681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G026082F04AtanP3 : Rat := ((934775954483685384193449194675617487533719262360850352283285921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G026082F04AtanP4 : Rat := ((913994066777055885386145895559320989881836490085321664503447382383416238940634021761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G026082F04AtanP5 : Rat := ((893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G026082F04AtanP6 : Rat := ((873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G026082F04AtanH6_exact : hsum (-q11EdgeS004G026082F04AtanDown ^ 2) 6 0 = q11EdgeS004G026082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge8 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (-977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082F04AtanH5_exact : hsum (-q11EdgeS004G026082F04AtanDown ^ 2) 5 1 = q11EdgeS004G026082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge8 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (-977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-977768054893850819041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH6)) = q11EdgeS004G026082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F04AtanDown ^ 2) 5 0 q11EdgeS004G026082F04AtanH6 q11EdgeS004G026082F04AtanH5 q11EdgeS004G026082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_08f2574c17389d13 : q11EdgeS004G026082F04AtanH4 = N3.frac (822336588491012900239127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanH4_exact : hsum (-q11EdgeS004G026082F04AtanDown ^ 2) 4 2 = q11EdgeS004G026082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge8 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (-977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F04AtanH4 = N3.frac (822336588491012900239127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_08f2574c17389d13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-977768054893850819041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-977768054893850819041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH5) = N3.frac (-977768054893850819041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-977768054893850819041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822336588491012900239127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH5)) = N3.frac (822336588491012900239127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822336588491012900239127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822336588491012900239127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH5)) = q11EdgeS004G026082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F04AtanDown ^ 2) 4 1 q11EdgeS004G026082F04AtanH5 q11EdgeS004G026082F04AtanH4 q11EdgeS004G026082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8bbe4bba72b4fa84 : q11EdgeS004G026082F04AtanH3 = N3.frac (559561705185381793907340776925832984551633942655) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanH3_exact : hsum (-q11EdgeS004G026082F04AtanDown ^ 2) 3 3 = q11EdgeS004G026082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge8 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (-977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F04AtanH3 = N3.frac (559561705185381793907340776925832984551633942655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8bbe4bba72b4fa84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F04AtanH4 = N3.frac (822336588491012900239127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_08f2574c17389d13
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-977768054893850819041 : Int) * (822336588491012900239127 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-804054446596902713105780996595298493704817207 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH4) = N3.frac (-804054446596902713105780996595298493704817207) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-804054446596902713105780996595298493704817207 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559561705185381793907340776925832984551633942655 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH4)) = N3.frac (559561705185381793907340776925832984551633942655) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559561705185381793907340776925832984551633942655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559561705185381793907340776925832984551633942655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH4)) = q11EdgeS004G026082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F04AtanDown ^ 2) 3 2 q11EdgeS004G026082F04AtanH4 q11EdgeS004G026082F04AtanH3 q11EdgeS004G026082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a17c150bc13e102b : q11EdgeS004G026082F04AtanH2 = N3.frac (296196280845005308271469154579903733725531076007215975454641891562837733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanH2_exact : hsum (-q11EdgeS004G026082F04AtanDown ^ 2) 2 4 = q11EdgeS004G026082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge8 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (-977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F04AtanH2 = N3.frac (296196280845005308271469154579903733725531076007215975454641891562837733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a17c150bc13e102b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F04AtanH3 = N3.frac (559561705185381793907340776925832984551633942655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8bbe4bba72b4fa84
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-977768054893850819041 : Int) * (559561705185381793907340776925832984551633942655 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-547121560072197154359741740993986236751516269982778443166987776093855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH3) = N3.frac (-547121560072197154359741740993986236751516269982778443166987776093855) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-547121560072197154359741740993986236751516269982778443166987776093855 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296196280845005308271469154579903733725531076007215975454641891562837733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH3)) = N3.frac (296196280845005308271469154579903733725531076007215975454641891562837733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296196280845005308271469154579903733725531076007215975454641891562837733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296196280845005308271469154579903733725531076007215975454641891562837733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH3)) = q11EdgeS004G026082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F04AtanDown ^ 2) 2 3 q11EdgeS004G026082F04AtanH3 q11EdgeS004G026082F04AtanH2 q11EdgeS004G026082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d1e720fe6e0fa8a0 : q11EdgeS004G026082F04AtanH1 = N3.frac (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanH1_exact : hsum (-q11EdgeS004G026082F04AtanDown ^ 2) 1 5 = q11EdgeS004G026082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge8 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (-977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F04AtanH1 = N3.frac (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d1e720fe6e0fa8a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F04AtanH2 = N3.frac (296196280845005308271469154579903733725531076007215975454641891562837733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a17c150bc13e102b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-977768054893850819041 : Int) * (296196280845005308271469154579903733725531076007215975454641891562837733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-289611261388613604118470553367063057025761478973601580859744991266586276031973597160229674053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH2) = N3.frac (-289611261388613604118470553367063057025761478973601580859744991266586276031973597160229674053) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-289611261388613604118470553367063057025761478973601580859744991266586276031973597160229674053 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH2)) = N3.frac (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH2)) = q11EdgeS004G026082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F04AtanDown ^ 2) 1 4 q11EdgeS004G026082F04AtanH2 q11EdgeS004G026082F04AtanH1 q11EdgeS004G026082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_18d1e51664a0f5e2 : q11EdgeS004G026082F04AtanH0 = N3.frac (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanH0_exact : hsum (-q11EdgeS004G026082F04AtanDown ^ 2) 0 6 = q11EdgeS004G026082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge8 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (-977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F04AtanH0 = N3.frac (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18d1e51664a0f5e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F04AtanH1 = N3.frac (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d1e720fe6e0fa8a0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-977768054893850819041 : Int) * (37354813581272689270122405768438245359205374435972900330896130512802380143594488733108953834427 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-36524343416283398945738728753267842670488638550357211541799725982084571495936662641223036104526610834251231452924507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH1) = N3.frac (-36524343416283398945738728753267842670488638550357211541799725982084571495936662641223036104526610834251231452924507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-36524343416283398945738728753267842670488638550357211541799725982084571495936662641223036104526610834251231452924507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH1)) = N3.frac (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F04AtanDown ^ 2)) * q11EdgeS004G026082F04AtanH1)) = q11EdgeS004G026082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F04AtanDown ^ 2) 0 5 q11EdgeS004G026082F04AtanH1 q11EdgeS004G026082F04AtanH0 q11EdgeS004G026082F04AtanH1_exact hBridge33
theorem q11EdgeS004G026082F04AtanP0_exact : (q11EdgeS004G026082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92c3d9af256babd9 : q11EdgeS004G026082F04AtanP1 = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanP1_exact : (q11EdgeS004G026082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G026082F04AtanP1 = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_92c3d9af256babd9
  have hBridge2 : q11EdgeS004G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge10 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (977768054893850819041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04AtanP0 * (q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (977768054893850819041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (977768054893850819041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F04AtanP0 * (q11EdgeS004G026082F04AtanDown ^ 2)) = q11EdgeS004G026082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04AtanDown ^ 2) 0 q11EdgeS004G026082F04AtanP0 q11EdgeS004G026082F04AtanP1 q11EdgeS004G026082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d7e49536d317a6c1 : q11EdgeS004G026082F04AtanP2 = N3.frac (956030369170904468599018719128266528159681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanP2_exact : (q11EdgeS004G026082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G026082F04AtanP2 = N3.frac (956030369170904468599018719128266528159681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7e49536d317a6c1
  have hBridge2 : q11EdgeS004G026082F04AtanP1 = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_92c3d9af256babd9
  have hBridge3 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge10 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (977768054893850819041 : Int) * (977768054893850819041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (956030369170904468599018719128266528159681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04AtanP1 * (q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (956030369170904468599018719128266528159681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (956030369170904468599018719128266528159681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (956030369170904468599018719128266528159681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F04AtanP1 * (q11EdgeS004G026082F04AtanDown ^ 2)) = q11EdgeS004G026082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04AtanDown ^ 2) 1 q11EdgeS004G026082F04AtanP1 q11EdgeS004G026082F04AtanP2 q11EdgeS004G026082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_96374418f0189d97 : q11EdgeS004G026082F04AtanP3 = N3.frac (934775954483685384193449194675617487533719262360850352283285921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanP3_exact : (q11EdgeS004G026082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G026082F04AtanP3 = N3.frac (934775954483685384193449194675617487533719262360850352283285921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_96374418f0189d97
  have hBridge2 : q11EdgeS004G026082F04AtanP2 = N3.frac (956030369170904468599018719128266528159681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7e49536d317a6c1
  have hBridge3 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge10 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (956030369170904468599018719128266528159681 : Int) * (977768054893850819041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (934775954483685384193449194675617487533719262360850352283285921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04AtanP2 * (q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (934775954483685384193449194675617487533719262360850352283285921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (934775954483685384193449194675617487533719262360850352283285921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (934775954483685384193449194675617487533719262360850352283285921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F04AtanP2 * (q11EdgeS004G026082F04AtanDown ^ 2)) = q11EdgeS004G026082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04AtanDown ^ 2) 2 q11EdgeS004G026082F04AtanP2 q11EdgeS004G026082F04AtanP3 q11EdgeS004G026082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2fe0a9158ab853da : q11EdgeS004G026082F04AtanP4 = N3.frac (913994066777055885386145895559320989881836490085321664503447382383416238940634021761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanP4_exact : (q11EdgeS004G026082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G026082F04AtanP4 = N3.frac (913994066777055885386145895559320989881836490085321664503447382383416238940634021761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fe0a9158ab853da
  have hBridge2 : q11EdgeS004G026082F04AtanP3 = N3.frac (934775954483685384193449194675617487533719262360850352283285921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_96374418f0189d97
  have hBridge3 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge10 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (934775954483685384193449194675617487533719262360850352283285921 : Int) * (977768054893850819041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (913994066777055885386145895559320989881836490085321664503447382383416238940634021761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04AtanP3 * (q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (913994066777055885386145895559320989881836490085321664503447382383416238940634021761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (913994066777055885386145895559320989881836490085321664503447382383416238940634021761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (913994066777055885386145895559320989881836490085321664503447382383416238940634021761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F04AtanP3 * (q11EdgeS004G026082F04AtanDown ^ 2)) = q11EdgeS004G026082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04AtanDown ^ 2) 3 q11EdgeS004G026082F04AtanP3 q11EdgeS004G026082F04AtanP4 q11EdgeS004G026082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_55e93ff739ba6925 : q11EdgeS004G026082F04AtanP5 = N3.frac (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanP5_exact : (q11EdgeS004G026082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G026082F04AtanP5 = N3.frac (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55e93ff739ba6925
  have hBridge2 : q11EdgeS004G026082F04AtanP4 = N3.frac (913994066777055885386145895559320989881836490085321664503447382383416238940634021761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fe0a9158ab853da
  have hBridge3 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge10 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (913994066777055885386145895559320989881836490085321664503447382383416238940634021761 : Int) * (977768054893850819041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04AtanP4 * (q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F04AtanP4 * (q11EdgeS004G026082F04AtanDown ^ 2)) = q11EdgeS004G026082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04AtanDown ^ 2) 4 q11EdgeS004G026082F04AtanP4 q11EdgeS004G026082F04AtanP5 q11EdgeS004G026082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90c24c90688b00c7 : q11EdgeS004G026082F04AtanP6 = N3.frac (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanP6_exact : (q11EdgeS004G026082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G026082F04AtanP6 = N3.frac (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_90c24c90688b00c7
  have hBridge2 : q11EdgeS004G026082F04AtanP5 = N3.frac (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55e93ff739ba6925
  have hBridge3 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31269282929 : Int) * (-31269282929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (977768054893850819041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F04AtanDown ^ 2) = (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanDown) := pow_two q11EdgeS004G026082F04AtanDown
  have hBridge10 : (q11EdgeS004G026082F04AtanDown ^ 2) = N3.frac (977768054893850819041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (893674200857122330090544761160160457138136466464617678337582069152774637132446868856152101620899667151201 : Int) * (977768054893850819041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F04AtanP5 * (q11EdgeS004G026082F04AtanDown ^ 2)) = N3.frac (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F04AtanP5 * (q11EdgeS004G026082F04AtanDown ^ 2)) = q11EdgeS004G026082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F04AtanDown ^ 2) 5 q11EdgeS004G026082F04AtanP5 q11EdgeS004G026082F04AtanP6 q11EdgeS004G026082F04AtanP5_exact hBridge19
def q11EdgeS004G026082F04AtanSeries : QI := ⟨((-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561 : Rat) / (45045 * 2 ^ 494)), ((-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G026082F04AtanShifted : QI := ⟨((28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G026082F04AtanPositive : QI := ⟨((316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G026082F04AtanValue : QI := ⟨((98893355839 : Rat) / 68719476736), ((791146846713 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8c08b4a7b04fb8bd : q11EdgeS004G026082F04AtanSeries.lo = N3.frac (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c29c7e35042acd9a : q11EdgeS004G026082F04AtanSeries.hi = N3.frac (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanSeries_exact : atser q11EdgeS004G026082F04AtanRatio = q11EdgeS004G026082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082F04AtanRatio q11EdgeS004G026082F04AtanDown q11EdgeS004G026082F04AtanUp q11EdgeS004G026082F04AtanH0 q11EdgeS004G026082F04AtanP6 q11EdgeS004G026082F04AtanSeries
    q11EdgeS004G026082F04AtanDown_exact q11EdgeS004G026082F04AtanUp_exact q11EdgeS004G026082F04AtanH0_exact q11EdgeS004G026082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F04AtanDown = N3.frac (-31269282929) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G026082F04AtanUp = N3.frac (-125077131715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F04AtanH0 = N3.frac (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18d1e51664a0f5e2
  have hBridge7 : q11EdgeS004G026082F04AtanP6 = N3.frac (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_90c24c90688b00c7
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31269282929 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31269282928 rfl
  have hBridge11 : q11EdgeS004G026082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-31269282929 : Int) * (8496472623490396005463440892934083521992092397209816082485752564374879549643928010393178999718987932627934142697895333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-265678606362424084209087763047024254596487530869063589259301398546925394658112086163892366673954245158879663196799548540405670357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanH0) = N3.frac (-265678606362424084209087763047024254596487530869063589259301398546925394658112086163892366673954245158879663196799548540405670357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082F04AtanDown) = N3.frac (31269282929) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31269282929) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31269282929 : Int) * (873806085080885049124527533889228666956587251993449742627963716249777501453311825578402251653364784125192156699239297036818241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (27323289699476040450800915210632926932643040142857799256976029430560567526242316158072559078719721469655641304320216338119340907777107889 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082F04AtanDown) * q11EdgeS004G026082F04AtanP6) = N3.frac (27323289699476040450800915210632926932643040142857799256976029430560567526242316158072559078719721469655641304320216338119340907777107889) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27323289699476040450800915210632926932643040142857799256976029430560567526242316158072559078719721469655641304320216338119340907777107889 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (27323289699476040450800915210632926932643040142857799256976029430560567526242316158072559078719721469655641304320216338119340907777107889 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082F04AtanDown) * q11EdgeS004G026082F04AtanP6) / (13 : Rat)) = N3.frac (27323289699476040450800915210632926932643040142857799256976029430560567526242316158072559078719721469655641304320216338119340907777107889) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-265678606362424084209087763047024254596487530869063589259301398546925394658112086163892366673954245158879663196799548540405670357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (27323289699476040450800915210632926932643040142857799256976029430560567526242316158072559078719721469655641304320216338119340907777107889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanH0) - (((-q11EdgeS004G026082F04AtanDown) * q11EdgeS004G026082F04AtanP6) / (13 : Rat))) = N3.frac (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-265678606362424084209087763047024254596487530869063589259301398546925394658112086163892366673954245158879663196799548540405670357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (27323289699476040450800915210632926932643040142857799256976029430560567526242316158072559078719721469655641304320216338119340907777107889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-260963403147402674933345151828650644199044072412210848471005194970967298038508524108223903332792288084517624768739013864396516586618135621480379023934791 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanH0) + (((-q11EdgeS004G026082F04AtanDown) * q11EdgeS004G026082F04AtanP6) / (13 : Rat))) = N3.frac (-260963403147402674933345151828650644199044072412210848471005194970967298038508524108223903332792288084517624768739013864396516586618135621480379023934791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-125077131715 : Int) * 274877906944 - (-31269282929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G026082F04AtanUp - q11EdgeS004G026082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-260963403147402674933345151828650644199044072412210848471005194970967298038508524108223903332792288084517624768739013864396516586618135621480379023934791 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanH0) + (((-q11EdgeS004G026082F04AtanDown) * q11EdgeS004G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F04AtanUp - q11EdgeS004G026082F04AtanDown)) = N3.frac (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082F04AtanSeries.lo = N3.frac (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8c08b4a7b04fb8bd
  have hBridge53 : q11EdgeS004G026082F04AtanSeries.hi = N3.frac (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c29c7e35042acd9a
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanH0) - (((-q11EdgeS004G026082F04AtanDown) * q11EdgeS004G026082F04AtanP6) / (13 : Rat))) = q11EdgeS004G026082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082F04AtanDown * q11EdgeS004G026082F04AtanH0) + (((-q11EdgeS004G026082F04AtanDown) * q11EdgeS004G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F04AtanUp - q11EdgeS004G026082F04AtanDown)) = q11EdgeS004G026082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1b21f5a433e6d421 : q11EdgeS004G026082F04AtanShifted.lo = N3.frac (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e85486abed03671 : q11EdgeS004G026082F04AtanShifted.hi = N3.frac (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanShifted_exact : atanS q11EdgeS004G026082F04AtanReduced = q11EdgeS004G026082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082F04AtanReduced q11EdgeS004G026082F04AtanRatio q11EdgeS004G026082F04AtanIndex q11EdgeS004G026082F04AtanSeries q11EdgeS004G026082F04AtanShifted
    q11EdgeS004G026082F04AtanIndex_exact q11EdgeS004G026082F04AtanRatio_exact q11EdgeS004G026082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082F04AtanSeries.lo = N3.frac (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8c08b4a7b04fb8bd
  have hBridge9 : q11EdgeS004G026082F04AtanSeries.hi = N3.frac (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c29c7e35042acd9a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-260963403147592025330962520788974694541453758595854064739195199519818141922462308841180762583767730918933152438523727458635455685841302653971274381605561 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G026082F04AtanSeries.lo) = N3.frac (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-260963403145307286111847832636023809579759901900213422865106939481342995573094642717307550727593678428235930060855202806108243947577107389137278404445511 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G026082F04AtanSeries.hi) = N3.frac (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082F04AtanShifted.lo = N3.frac (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b21f5a433e6d421
  have hBridge21 : q11EdgeS004G026082F04AtanShifted.hi = N3.frac (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e85486abed03671
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G026082F04AtanSeries.lo) = q11EdgeS004G026082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G026082F04AtanSeries.hi) = q11EdgeS004G026082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a3f639fd4e2486f5 : q11EdgeS004G026082F04AtanPositive.lo = N3.frac (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8c90d335741a02e : q11EdgeS004G026082F04AtanPositive.hi = N3.frac (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F04AtanPositive_exact : atanP q11EdgeS004G026082F04AtanMagnitude = q11EdgeS004G026082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082F04AtanMagnitude q11EdgeS004G026082F04AtanReduced q11EdgeS004G026082F04AtanShifted q11EdgeS004G026082F04AtanPositive
    q11EdgeS004G026082F04AtanReduced_exact q11EdgeS004G026082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F04AtanMagnitude = N3.frac (38948536082193683046781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (38948536082193683046781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33788808991043683046780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082F04AtanShifted.lo = N3.frac (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b21f5a433e6d421
  have hBridge24 : q11EdgeS004G026082F04AtanShifted.hi = N3.frac (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e85486abed03671
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28938675914444526196887928197199941684288318220503336769960249524507196543610510954341736328423261712778995157598317445832491372744340165893681784255696855113218843497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F04AtanShifted.hi) = N3.frac (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28938675914226636485152918345663459024385305872822709233834997986363995262116489015183794014702623422650799819962403532464109913296657690227581810963849722877193559191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F04AtanShifted.lo) = N3.frac (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082F04AtanPositive.lo = N3.frac (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3f639fd4e2486f5
  have hBridge46 : q11EdgeS004G026082F04AtanPositive.hi = N3.frac (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8c90d335741a02e
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F04AtanShifted.hi) = q11EdgeS004G026082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F04AtanShifted.lo) = q11EdgeS004G026082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082F04AtanValue_exact : atanI q11EdgeS004G026082F04AtanArgument = q11EdgeS004G026082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082F04AtanArgument q11EdgeS004G026082F04AtanMagnitude q11EdgeS004G026082F04AtanPositive q11EdgeS004G026082F04AtanValue
    q11EdgeS004G026082F04AtanMagnitude_exact q11EdgeS004G026082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F04AtanArgument = N3.frac (38948536082193683046781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (38948536082193683046781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38948536082193683046781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F04AtanPositive.lo = N3.frac (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3f639fd4e2486f5
  have hBridge10 : q11EdgeS004G026082F04AtanPositive.hi = N3.frac (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8c90d335741a02e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1582293693424 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152145764322212871900516207368353714181687294292555919687464442106463320233339581612271707926939023179917717927223199435876442956978600394028395208117645503177601056768 rfl
  have hInt13 : (316192676308422738103294066060151791418054657126716466531847725151872620497916248500394465847490300935020807056276932989195424096957726246780265013273388783163789089943 : Int) * 1099511627776 < ((1582293693424 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67571678566824425072271366406698123697133960920480995141364816090919289102810953322602023967584407821479788498345177639632079018761307124130731319882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G026082F04AtanPositive.lo) = N3.frac (1582293693424) 1099511627776 := root129_rdn_cert (1582293693424 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1582293693426 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 172000594266489082366531350333485101075384757130378634157082896911297608898687956264410488477061855097734163827325138072208342033076471674066500641181535917718963748863 rfl
  have hInt17 : (316192676308640627816127663126133460562821607343272353257367082966081006353554416730539321207891691899823371053385464057570793088533250607823907596443935452990610006889 : Int) * 1099511627776 ≤ (1582293693426 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47716848622548214606256223441566736803436498082658280671746361286085000437462578670463243417461575903663342598243239003300179942663435844092625886818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G026082F04AtanPositive.hi) = N3.frac (1582293693426) 1099511627776 := root129_rup_cert (1582293693426 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082F04AtanValue.lo = N3.frac (98893355839) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G026082F04AtanValue.hi = N3.frac (791146846713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582293693424 : Int) * 68719476736 = (98893355839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082F04AtanPositive.lo) = q11EdgeS004G026082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582293693426 : Int) * 549755813888 = (791146846713 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082F04AtanPositive.hi) = q11EdgeS004G026082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082F04 : EV := ⟨⟨((949762823727 : Rat) / 137438953472), ((7598102589971 : Rat) / 1099511627776)⟩, ⟨((4126745747989 : Rat) / 2199023255552), ((1031686437009 : Rat) / 549755813888)⟩, ⟨((98893355839 : Rat) / 68719476736), ((791146846713 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G026082F04AtU_exact : edge q11EdgeS004G026082F04U q11EdgeS004G026082Y = q11EdgeS004G026082F04 := by
  refine q11Edge082_exact q11EdgeS004G026082F04U q11EdgeS004G026082Y q11EdgeS004G026082F04LogArgument q11EdgeS004G026082F04AtanArgument q11EdgeS004G026082F04LogValue q11EdgeS004G026082F04AtanValue q11EdgeS004G026082F04
    q11EdgeS004G026082F04LogArgument_exact q11EdgeS004G026082F04AtanArgument_exact q11EdgeS004G026082F04LogValue_exact q11EdgeS004G026082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F04U = N3.frac (38948536082193683046781) (6015342333485144845000) := rfl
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
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (38948536082193683046781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38948536082193683046781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082F04LogValue.lo = N3.frac (4126745747989) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G026082F04LogValue.hi = N3.frac (1031686437009) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4126745747989 : Int) * (2199023255552 : Int) = (4126745747989 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.lo) = N3.frac (4126745747989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1031686437009 : Int) * (549755813888 : Int) = (1031686437009 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.hi) = N3.frac (1031686437009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082F04AtanValue.lo = N3.frac (98893355839) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G026082F04AtanValue.hi = N3.frac (791146846713) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4126745747989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1927722492437 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.lo) - (1 : Rat)) = N3.frac (1927722492437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38948536082193683046781 : Int) * (1927722492437 : Int) * (13227877681440267679282170429440000 : Int) = (75081969053138833777517461389695297 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.lo) - (1 : Rat))) = N3.frac (75081969053138833777517461389695297) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (645892464914075570277449728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (98893355839 : Int) * (645892464914075570277449728 : Int) = (797285511339414590195078125 : Int) * 1203068466697028969 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.lo) = N3.frac (797285511339414590195078125) (645892464914075570277449728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (645892464914075570277449728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((75081969053138833777517461389695297 : Int) * 645892464914075570277449728 + (797285511339414590195078125 : Int) * 13227877681440267679282170429440000) * (13227877681440267679282170429440000 : Int) = (91410376325370044584712661389695297 : Int) * 13227877681440267679282170429440000 * 645892464914075570277449728 := rfl
  have hBridge57 : ((q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.lo)) = N3.frac (91410376325370044584712661389695297) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1031686437009 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (481930623121 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.hi) - (1 : Rat)) = N3.frac (481930623121) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (114033428288278169648984227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38948536082193683046781 : Int) * (481930623121 : Int) * (114033428288278169648984227840000 : Int) = (647258353922150129080866935283569 : Int) * 6015342333485144845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.hi) - (1 : Rat))) = N3.frac (647258353922150129080866935283569) (114033428288278169648984227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (791146846713 : Int) * (5167139719312604562219597824 : Int) = (6378284090723378795140546875 : Int) * 1203068466697028969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.hi) = N3.frac (6378284090723378795140546875) (5167139719312604562219597824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (114033428288278169648984227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((647258353922150129080866935283569 : Int) * 5167139719312604562219597824 + (6378284090723378795140546875 : Int) * 114033428288278169648984227840000) * (3306969420360066919820542607360000 : Int) = (22852594081805316172235091123223501 : Int) * 114033428288278169648984227840000 * 5167139719312604562219597824 := rfl
  have hBridge77 : ((q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.hi)) = N3.frac (22852594081805316172235091123223501) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13227877681440267679282170429440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7598102589816 : Int) * 13227877681440267679282170429440000 ≤ (91410376325370044584712661389695297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3787836024973022059425386538729472 rfl
  have hInt80 : (91410376325370044584712661389695297 : Int) * 1099511627776 < ((7598102589816 : Int)+1) * 13227877681440267679282170429440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9440041656467245619856783890710527 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.lo))) = N3.frac (7598102589816) 1099511627776 := root129_rdn_cert (7598102589816 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3306969420360066919820542607360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7598102589971 : Int)-1) * 3306969420360066919820542607360000 < (22852594081805316172235091123223501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533175813557504450406996588363775 rfl
  have hInt84 : (22852594081805316172235091123223501 : Int) * 1099511627776 ≤ (7598102589971 : Int) * 3306969420360066919820542607360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2773793606802562469413546018996224 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.hi))) = N3.frac (7598102589971) 1099511627776 := root129_rup_cert (7598102589971 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082F04.g.lo = N3.frac (949762823727) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7598102589816 : Int) * 137438953472 = (949762823727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.lo))) = q11EdgeS004G026082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082F04.g.hi = N3.frac (7598102589971) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7598102589971 : Int) * 1099511627776 = (7598102589971 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F04AtanValue.hi))) = q11EdgeS004G026082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082F04.l.lo = N3.frac (4126745747989) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4126745747989 : Int) * 2199023255552 = (4126745747989 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.lo) = q11EdgeS004G026082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082F04.l.hi = N3.frac (1031686437009) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1031686437009 : Int) * 549755813888 = (1031686437009 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F04LogValue.hi) = q11EdgeS004G026082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082F04.a.lo = N3.frac (98893355839) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98893355839 : Int) * 68719476736 = (98893355839 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G026082F04AtanValue.lo = q11EdgeS004G026082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082F04.a.hi = N3.frac (791146846713) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791146846713 : Int) * 549755813888 = (791146846713 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G026082F04AtanValue.hi = q11EdgeS004G026082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082F04_exact : edge (q11EdgeS004G026082X + frequencyEdge 4) q11EdgeS004G026082Y = q11EdgeS004G026082F04 := by
  rw [q11EdgeS004G026082F04U_exact]
  exact q11EdgeS004G026082F04AtU_exact

end Li2Lean.P0.Q11Data
end
