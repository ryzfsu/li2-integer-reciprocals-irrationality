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
def q11EdgeS004G026082P02U : Rat := ((8871824414767958821781 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082P02LogArgument : Rat := ((105332052101620075452958962274619261720011961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082P02AtanArgument : Rat := ((8871824414767958821781 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082P02U_exact : q11EdgeS004G026082X - pinnedEdge 2 = q11EdgeS004G026082P02U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (16 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (8871824414767958821781 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 2) = N3.frac (8871824414767958821781) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P02U = N3.frac (8871824414767958821781) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8871824414767958821781 : Int) * 6015342333485144845000 = (8871824414767958821781 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 2) = q11EdgeS004G026082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P02LogArgument_exact : q11EdgeS004G026082P02U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P02LogArgument := by
  have hBridge1 : q11EdgeS004G026082P02U = N3.frac (8871824414767958821781) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8871824414767958821781 : Int) * (8871824414767958821781 : Int) * (36184343389018507536765812290630074025000000 : Int) = (78709268446472835044636462274619261720011961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082P02U * q11EdgeS004G026082P02U) = N3.frac (78709268446472835044636462274619261720011961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02U ^ 2) = (q11EdgeS004G026082P02U * q11EdgeS004G026082P02U) := pow_two q11EdgeS004G026082P02U
  have hBridge8 : (q11EdgeS004G026082P02U ^ 2) = N3.frac (78709268446472835044636462274619261720011961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78709268446472835044636462274619261720011961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (105332052101620075452958962274619261720011961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P02U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (105332052101620075452958962274619261720011961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P02LogArgument = N3.frac (105332052101620075452958962274619261720011961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105332052101620075452958962274619261720011961 : Int) * 36184343389018507536765812290630074025000000 = (105332052101620075452958962274619261720011961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082P02U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P02AtanArgument_exact : q11EdgeS004G026082P02U / q11EdgeS004G026082Y = q11EdgeS004G026082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P02U = N3.frac (8871824414767958821781) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8871824414767958821781 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (8871824414767958821781 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P02U / q11EdgeS004G026082Y) = N3.frac (8871824414767958821781) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P02AtanArgument = N3.frac (8871824414767958821781) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8871824414767958821781 : Int) * 5159727091150000000000 = (8871824414767958821781 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P02U / q11EdgeS004G026082Y) = q11EdgeS004G026082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P02LogK : Int := 2
def q11EdgeS004G026082P02LogDown : Rat := ((800165245629 : Rat) / 1099511627776)
def q11EdgeS004G026082P02LogUp : Rat := ((400082622815 : Rat) / 549755813888)
def q11EdgeS004G026082P02LogY : Rat := ((-299346382147 : Rat) / 1899676873405)
theorem q11EdgeS004G026082P02LogK_exact : logRed q11EdgeS004G026082P02LogArgument = q11EdgeS004G026082P02LogK := by
  have hBridge1 : q11EdgeS004G026082P02LogArgument = N3.frac (105332052101620075452958962274619261720011961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7039278085700727545817402738033751064453641 : Int) * 105332052101620075452958962274619261720011961 + (-20491227327503356574836619579320321853246098 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P02LogArgument.num = (105332052101620075452958962274619261720011961 : Int) ∧ q11EdgeS004G026082P02LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (7039278085700727545817402738033751064453641) (-20491227327503356574836619579320321853246098) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 105332052101620075452958962274619261720011961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (105332052101620075452958962274619261720011961 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 105332052101620075452958962274619261720011961 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105332052101620075452958962274619261720011961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (105332052101620075452958962274619261720011961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P02LogArgument / pow2z (2 : Int)) = N3.frac (105332052101620075452958962274619261720011961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (144737373556074030147063249162520296100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144737373556074030147063249162520296099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (105332052101620075452958962274619261720011961 : Int) * 3 ≤ (4 : Int) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262953337919435894229376109826223399239964117 rfl
  have hBridge42 : (q11EdgeS004G026082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (144737373556074030147063249162520296100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144737373556074030147063249162520296099999999 rfl
  have hInt45 : (2 : Int) * 144737373556074030147063249162520296100000000 ≤ (105332052101620075452958962274619261720011961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26521409192712166064750388498817192960035883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 105332052101620075452958962274619261720011961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G026082P02LogDown_exact : rdn (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK) = q11EdgeS004G026082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogArgument = N3.frac (105332052101620075452958962274619261720011961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105332052101620075452958962274619261720011961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (105332052101620075452958962274619261720011961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK) = N3.frac (105332052101620075452958962274619261720011961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (144737373556074030147063249162520296100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (800165245629 : Int) * 144737373556074030147063249162520296100000000 ≤ (105332052101620075452958962274619261720011961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46425390470033367167518714859406046399828736 rfl
  have hInt18 : (105332052101620075452958962274619261720011961 : Int) * 1099511627776 < ((800165245629 : Int)+1) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98311983086040662979544534303114249700171263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK)) = N3.frac (800165245629) 1099511627776 := root129_rdn_cert (800165245629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P02LogDown = N3.frac (800165245629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800165245629 : Int) * 1099511627776 = (800165245629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK)) = q11EdgeS004G026082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P02LogUp_exact : rup (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK) = q11EdgeS004G026082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogArgument = N3.frac (105332052101620075452958962274619261720011961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105332052101620075452958962274619261720011961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (105332052101620075452958962274619261720011961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK) = N3.frac (105332052101620075452958962274619261720011961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (144737373556074030147063249162520296100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((800165245630 : Int)-1) * 144737373556074030147063249162520296100000000 < (105332052101620075452958962274619261720011961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46425390470033367167518714859406046399828735 rfl
  have hInt18 : (105332052101620075452958962274619261720011961 : Int) * 1099511627776 ≤ (800165245630 : Int) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98311983086040662979544534303114249700171264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK)) = N3.frac (800165245630) 1099511627776 := root129_rup_cert (800165245630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P02LogUp = N3.frac (400082622815) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800165245630 : Int) * 549755813888 = (400082622815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P02LogArgument / pow2z q11EdgeS004G026082P02LogK)) = q11EdgeS004G026082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P02LogY_exact : logCoordinate q11EdgeS004G026082P02LogDown = q11EdgeS004G026082P02LogY := by
  have hBridge1 : q11EdgeS004G026082P02LogDown = N3.frac (800165245629) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((800165245629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-299346382147 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P02LogDown - (1 : Rat)) = N3.frac (-299346382147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((800165245629 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1899676873405 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P02LogDown + (1 : Rat)) = N3.frac (1899676873405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-299346382147 : Int) * 1099511627776 * (1899676873405 : Int) = (-299346382147 : Int) * 1099511627776 * (1899676873405 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P02LogDown - (1 : Rat)) / (q11EdgeS004G026082P02LogDown + (1 : Rat))) = N3.frac (-299346382147) (1899676873405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P02LogDown = ((q11EdgeS004G026082P02LogDown - (1 : Rat)) / (q11EdgeS004G026082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P02LogDown = N3.frac (-299346382147) (1899676873405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt23 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-299346382147 : Int) * 1899676873405 = (-299346382147 : Int) * 1899676873405 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P02LogDown = q11EdgeS004G026082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P02LogH0 : Rat := ((427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012 : Rat) / 424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125)
def q11EdgeS004G026082P02LogH1 : Rat := ((39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343 : Rat) / 117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125)
def q11EdgeS004G026082P02LogH2 : Rat := ((6631716893748690187538610284228883846819698014752991978556094062818856598752 : Rat) / 32569541789002457708662788741362780324994484305403761868686281327257627078125)
def q11EdgeS004G026082P02LogH3 : Rat := ((1314706261942340236649953561377240540648467062252703 : Rat) / 9025103213294575707132603059932637554620695735533125)
def q11EdgeS004G026082P02LogH4 : Rat := ((40502968765388240202200756 : Rat) / 357268450111629843233108475)
def q11EdgeS004G026082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P02LogP1 : Rat := ((89608256504497760329609 : Rat) / 3608772223349796396294025)
def q11EdgeS004G026082P02LogP2 : Rat := ((8029639633775865172602485481399604460322092881 : Rat) / 13023236960021032766425112640595436586754250700625)
def q11EdgeS004G026082P02LogP3 : Rat := ((719522007942069184501833516942735434254238693493572499538751272413529 : Rat) / 46997895799426345899946304100090592099559140411838040214554518509751265625)
def q11EdgeS004G026082P02LogP4 : Rat := ((64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161 : Rat) / 169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625)
def q11EdgeS004G026082P02LogP5 : Rat := ((5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049 : Rat) / 612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625)
def q11EdgeS004G026082P02LogP6 : Rat := ((517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841 : Rat) / 2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625)
theorem q11EdgeS004G026082P02LogH6_exact : hsum (q11EdgeS004G026082P02LogY ^ 2) 6 0 = q11EdgeS004G026082P02LogH6 := by
  have hBridge1 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt2 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge6 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge8 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P02LogH5_exact : hsum (q11EdgeS004G026082P02LogY ^ 2) 5 1 = q11EdgeS004G026082P02LogH5 := by
  have hBridge1 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt2 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge6 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge8 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89608256504497760329609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3608772223349796396294025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH6)) = q11EdgeS004G026082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 5 0 q11EdgeS004G026082P02LogH6 q11EdgeS004G026082P02LogH5 q11EdgeS004G026082P02LogH6_exact hBridge32
theorem q11EdgeS004G026082P02LogH4_exact : hsum (q11EdgeS004G026082P02LogY ^ 2) 4 2 = q11EdgeS004G026082P02LogH4 := by
  have hBridge1 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt2 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge6 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge8 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogH4 = N3.frac (40502968765388240202200756) (357268450111629843233108475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39696494456847760359234275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89608256504497760329609 : Int) * (1 : Int) * (39696494456847760359234275 : Int) = (89608256504497760329609 : Int) * 3608772223349796396294025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH5) = N3.frac (89608256504497760329609) (39696494456847760359234275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39696494456847760359234275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (357268450111629843233108475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39696494456847760359234275 + (89608256504497760329609 : Int) * 9) * (357268450111629843233108475 : Int) = (40502968765388240202200756 : Int) * 9 * 39696494456847760359234275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH5)) = N3.frac (40502968765388240202200756) (357268450111629843233108475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (357268450111629843233108475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357268450111629843233108475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40502968765388240202200756 : Int) * 357268450111629843233108475 = (40502968765388240202200756 : Int) * 357268450111629843233108475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH5)) = q11EdgeS004G026082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 4 1 q11EdgeS004G026082P02LogH5 q11EdgeS004G026082P02LogH4 q11EdgeS004G026082P02LogH5_exact hBridge32
theorem q11EdgeS004G026082P02LogH3_exact : hsum (q11EdgeS004G026082P02LogY ^ 2) 3 3 = q11EdgeS004G026082P02LogH3 := by
  have hBridge1 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt2 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge6 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge8 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogH3 = N3.frac (1314706261942340236649953561377240540648467062252703) (9025103213294575707132603059932637554620695735533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P02LogH4 = N3.frac (40502968765388240202200756) (357268450111629843233108475) := rfl
  have hInt19 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357268450111629843233108475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1289300459042082243876086151418948222088670819361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89608256504497760329609 : Int) * (40502968765388240202200756 : Int) * (1289300459042082243876086151418948222088670819361875 : Int) = (3629400414322570396266772851184616937113748984404 : Int) * 3608772223349796396294025 * 357268450111629843233108475 := rfl
  have hBridge23 : ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH4) = N3.frac (3629400414322570396266772851184616937113748984404) (1289300459042082243876086151418948222088670819361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1289300459042082243876086151418948222088670819361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9025103213294575707132603059932637554620695735533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1289300459042082243876086151418948222088670819361875 + (3629400414322570396266772851184616937113748984404 : Int) * 7) * (9025103213294575707132603059932637554620695735533125 : Int) = (1314706261942340236649953561377240540648467062252703 : Int) * 7 * 1289300459042082243876086151418948222088670819361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH4)) = N3.frac (1314706261942340236649953561377240540648467062252703) (9025103213294575707132603059932637554620695735533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9025103213294575707132603059932637554620695735533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9025103213294575707132603059932637554620695735533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1314706261942340236649953561377240540648467062252703 : Int) * 9025103213294575707132603059932637554620695735533125 = (1314706261942340236649953561377240540648467062252703 : Int) * 9025103213294575707132603059932637554620695735533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH4)) = q11EdgeS004G026082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 3 2 q11EdgeS004G026082P02LogH4 q11EdgeS004G026082P02LogH3 q11EdgeS004G026082P02LogH4_exact hBridge32
theorem q11EdgeS004G026082P02LogH2_exact : hsum (q11EdgeS004G026082P02LogY ^ 2) 2 4 = q11EdgeS004G026082P02LogH2 := by
  have hBridge1 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt2 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge6 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge8 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogH2 = N3.frac (6631716893748690187538610284228883846819698014752991978556094062818856598752) (32569541789002457708662788741362780324994484305403761868686281327257627078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P02LogH3 = N3.frac (1314706261942340236649953561377240540648467062252703) (9025103213294575707132603059932637554620695735533125) := rfl
  have hInt19 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9025103213294575707132603059932637554620695735533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89608256504497760329609 : Int) * (1314706261942340236649953561377240540648467062252703 : Int) * (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) = (117808535948198645806052535956327781820801153672239604818837797367331183127 : Int) * 3608772223349796396294025 * 9025103213294575707132603059932637554620695735533125 := rfl
  have hBridge23 : ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH3) = N3.frac (117808535948198645806052535956327781820801153672239604818837797367331183127) (32569541789002457708662788741362780324994484305403761868686281327257627078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32569541789002457708662788741362780324994484305403761868686281327257627078125 + (117808535948198645806052535956327781820801153672239604818837797367331183127 : Int) * 5) * (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) = (6631716893748690187538610284228883846819698014752991978556094062818856598752 : Int) * 5 * 32569541789002457708662788741362780324994484305403761868686281327257627078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH3)) = N3.frac (6631716893748690187538610284228883846819698014752991978556094062818856598752) (32569541789002457708662788741362780324994484305403761868686281327257627078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6631716893748690187538610284228883846819698014752991978556094062818856598752 : Int) * 32569541789002457708662788741362780324994484305403761868686281327257627078125 = (6631716893748690187538610284228883846819698014752991978556094062818856598752 : Int) * 32569541789002457708662788741362780324994484305403761868686281327257627078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH3)) = q11EdgeS004G026082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 2 3 q11EdgeS004G026082P02LogH3 q11EdgeS004G026082P02LogH2 q11EdgeS004G026082P02LogH3_exact hBridge32
theorem q11EdgeS004G026082P02LogH1_exact : hsum (q11EdgeS004G026082P02LogY ^ 2) 1 5 = q11EdgeS004G026082P02LogH1 := by
  have hBridge1 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt2 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge6 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge8 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogH1 = N3.frac (39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343) (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P02LogH2 = N3.frac (6631716893748690187538610284228883846819698014752991978556094062818856598752) (32569541789002457708662788741362780324994484305403761868686281327257627078125) := rfl
  have hInt19 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32569541789002457708662788741362780324994484305403761868686281327257627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89608256504497760329609 : Int) * (6631716893748690187538610284228883846819698014752991978556094062818856598752 : Int) * (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) = (594256588480243750025893576412235412270933310743796830166126236565388605829566544295263300178047968 : Int) * 3608772223349796396294025 * 32569541789002457708662788741362780324994484305403761868686281327257627078125 := rfl
  have hBridge23 : ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH2) = N3.frac (594256588480243750025893576412235412270933310743796830166126236565388605829566544295263300178047968) (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 + (594256588480243750025893576412235412270933310743796830166126236565388605829566544295263300178047968 : Int) * 3) * (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) = (39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343 : Int) * 3 * 117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH2)) = N3.frac (39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343) (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343 : Int) * 117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 = (39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343 : Int) * 117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH2)) = q11EdgeS004G026082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 1 4 q11EdgeS004G026082P02LogH2 q11EdgeS004G026082P02LogH1 q11EdgeS004G026082P02LogH2_exact hBridge32
theorem q11EdgeS004G026082P02LogH0_exact : hsum (q11EdgeS004G026082P02LogY ^ 2) 0 6 = q11EdgeS004G026082P02LogH0 := by
  have hBridge1 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt2 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge6 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge8 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P02LogH0 = N3.frac (427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012) (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P02LogH1 = N3.frac (39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343) (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125) := rfl
  have hInt19 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89608256504497760329609 : Int) * (39772942500274411951524296959642649382843820222561301978961768913024030242758716312482616379893282343 : Int) * (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) = (3563984033503229989508408811613865245060610061202193875978759853779086762386732970857284468527668224508376491451296579793887 : Int) * 3608772223349796396294025 * 117536057735382504604495210149691241911718660735452515446386928029375924910787449304562059239145703125 := rfl
  have hBridge23 : ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH1) = N3.frac (3563984033503229989508408811613865245060610061202193875978759853779086762386732970857284468527668224508376491451296579793887) (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 + (3563984033503229989508408811613865245060610061202193875978759853779086762386732970857284468527668224508376491451296579793887 : Int) * 1) * (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) = (427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012 : Int) * 1 * 424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH1)) = N3.frac (427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012) (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012 : Int) * 424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 = (427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012 : Int) * 424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P02LogY ^ 2) * q11EdgeS004G026082P02LogH1)) = q11EdgeS004G026082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 0 5 q11EdgeS004G026082P02LogH1 q11EdgeS004G026082P02LogH0 q11EdgeS004G026082P02LogH1_exact hBridge32
theorem q11EdgeS004G026082P02LogP0_exact : (q11EdgeS004G026082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P02LogP0 := by
  have hBridge1 : q11EdgeS004G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P02LogP1_exact : (q11EdgeS004G026082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P02LogP1 := by
  have hBridge1 : q11EdgeS004G026082P02LogP1 = N3.frac (89608256504497760329609) (3608772223349796396294025) := rfl
  have hBridge2 : q11EdgeS004G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt4 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge8 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge10 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (89608256504497760329609 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1 * 3608772223349796396294025 := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogP0 * (q11EdgeS004G026082P02LogY ^ 2)) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89608256504497760329609 : Int) * 3608772223349796396294025 = (89608256504497760329609 : Int) * 3608772223349796396294025 := rfl
  have hBridge19 : (q11EdgeS004G026082P02LogP0 * (q11EdgeS004G026082P02LogY ^ 2)) = q11EdgeS004G026082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 0 q11EdgeS004G026082P02LogP0 q11EdgeS004G026082P02LogP1 q11EdgeS004G026082P02LogP0_exact hBridge19
theorem q11EdgeS004G026082P02LogP2_exact : (q11EdgeS004G026082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P02LogP2 := by
  have hBridge1 : q11EdgeS004G026082P02LogP2 = N3.frac (8029639633775865172602485481399604460322092881) (13023236960021032766425112640595436586754250700625) := rfl
  have hBridge2 : q11EdgeS004G026082P02LogP1 = N3.frac (89608256504497760329609) (3608772223349796396294025) := rfl
  have hBridge3 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt4 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge8 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge10 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge9.trans hBridge8
  have hInt11 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13023236960021032766425112640595436586754250700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89608256504497760329609 : Int) * (89608256504497760329609 : Int) * (13023236960021032766425112640595436586754250700625 : Int) = (8029639633775865172602485481399604460322092881 : Int) * 3608772223349796396294025 * 3608772223349796396294025 := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogP1 * (q11EdgeS004G026082P02LogY ^ 2)) = N3.frac (8029639633775865172602485481399604460322092881) (13023236960021032766425112640595436586754250700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13023236960021032766425112640595436586754250700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13023236960021032766425112640595436586754250700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8029639633775865172602485481399604460322092881 : Int) * 13023236960021032766425112640595436586754250700625 = (8029639633775865172602485481399604460322092881 : Int) * 13023236960021032766425112640595436586754250700625 := rfl
  have hBridge19 : (q11EdgeS004G026082P02LogP1 * (q11EdgeS004G026082P02LogY ^ 2)) = q11EdgeS004G026082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 1 q11EdgeS004G026082P02LogP1 q11EdgeS004G026082P02LogP2 q11EdgeS004G026082P02LogP1_exact hBridge19
theorem q11EdgeS004G026082P02LogP3_exact : (q11EdgeS004G026082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P02LogP3 := by
  have hBridge1 : q11EdgeS004G026082P02LogP3 = N3.frac (719522007942069184501833516942735434254238693493572499538751272413529) (46997895799426345899946304100090592099559140411838040214554518509751265625) := rfl
  have hBridge2 : q11EdgeS004G026082P02LogP2 = N3.frac (8029639633775865172602485481399604460322092881) (13023236960021032766425112640595436586754250700625) := rfl
  have hBridge3 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt4 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge8 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge10 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge9.trans hBridge8
  have hInt11 : (13023236960021032766425112640595436586754250700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46997895799426345899946304100090592099559140411838040214554518509751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8029639633775865172602485481399604460322092881 : Int) * (89608256504497760329609 : Int) * (46997895799426345899946304100090592099559140411838040214554518509751265625 : Int) = (719522007942069184501833516942735434254238693493572499538751272413529 : Int) * 13023236960021032766425112640595436586754250700625 * 3608772223349796396294025 := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogP2 * (q11EdgeS004G026082P02LogY ^ 2)) = N3.frac (719522007942069184501833516942735434254238693493572499538751272413529) (46997895799426345899946304100090592099559140411838040214554518509751265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46997895799426345899946304100090592099559140411838040214554518509751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46997895799426345899946304100090592099559140411838040214554518509751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (719522007942069184501833516942735434254238693493572499538751272413529 : Int) * 46997895799426345899946304100090592099559140411838040214554518509751265625 = (719522007942069184501833516942735434254238693493572499538751272413529 : Int) * 46997895799426345899946304100090592099559140411838040214554518509751265625 := rfl
  have hBridge19 : (q11EdgeS004G026082P02LogP2 * (q11EdgeS004G026082P02LogY ^ 2)) = q11EdgeS004G026082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 2 q11EdgeS004G026082P02LogP2 q11EdgeS004G026082P02LogP3 q11EdgeS004G026082P02LogP2_exact hBridge19
theorem q11EdgeS004G026082P02LogP4_exact : (q11EdgeS004G026082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P02LogP4 := by
  have hBridge1 : q11EdgeS004G026082P02LogP4 = N3.frac (64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161) (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625) := rfl
  have hBridge2 : q11EdgeS004G026082P02LogP3 = N3.frac (719522007942069184501833516942735434254238693493572499538751272413529) (46997895799426345899946304100090592099559140411838040214554518509751265625) := rfl
  have hBridge3 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt4 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge8 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge10 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge9.trans hBridge8
  have hInt11 : (46997895799426345899946304100090592099559140411838040214554518509751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (719522007942069184501833516942735434254238693493572499538751272413529 : Int) * (89608256504497760329609 : Int) * (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 : Int) = (64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161 : Int) * 46997895799426345899946304100090592099559140411838040214554518509751265625 * 3608772223349796396294025 := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogP3 * (q11EdgeS004G026082P02LogY ^ 2)) = N3.frac (64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161) (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161 : Int) * 169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 = (64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161 : Int) * 169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 := rfl
  have hBridge19 : (q11EdgeS004G026082P02LogP3 * (q11EdgeS004G026082P02LogY ^ 2)) = q11EdgeS004G026082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 3 q11EdgeS004G026082P02LogP3 q11EdgeS004G026082P02LogP4 q11EdgeS004G026082P02LogP3_exact hBridge19
theorem q11EdgeS004G026082P02LogP5_exact : (q11EdgeS004G026082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P02LogP5 := by
  have hBridge1 : q11EdgeS004G026082P02LogP5 = N3.frac (5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049) (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625) := rfl
  have hBridge2 : q11EdgeS004G026082P02LogP4 = N3.frac (64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161) (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625) := rfl
  have hBridge3 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt4 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge8 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge10 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge9.trans hBridge8
  have hInt11 : (169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64475112648304210169188573117564181157921908471546354015167567877381232625667442343990880161 : Int) * (89608256504497760329609 : Int) * (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 : Int) = (5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049 : Int) * 169604700916857871002157590403594865673475700916958896748033085179474639120905410251893303375390625 * 3608772223349796396294025 := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogP4 * (q11EdgeS004G026082P02LogY ^ 2)) = N3.frac (5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049) (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049 : Int) * 612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 = (5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049 : Int) * 612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 := rfl
  have hBridge19 : (q11EdgeS004G026082P02LogP4 * (q11EdgeS004G026082P02LogY ^ 2)) = q11EdgeS004G026082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 4 q11EdgeS004G026082P02LogP4 q11EdgeS004G026082P02LogP5 q11EdgeS004G026082P02LogP4_exact hBridge19
theorem q11EdgeS004G026082P02LogP6_exact : (q11EdgeS004G026082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P02LogP6 := by
  have hBridge1 : q11EdgeS004G026082P02LogP6 = N3.frac (517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841) (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625) := rfl
  have hBridge2 : q11EdgeS004G026082P02LogP5 = N3.frac (5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049) (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625) := rfl
  have hBridge3 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hInt4 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge8 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge10 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge9.trans hBridge8
  have hInt11 : (612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5777502432345631558787172206013167806692865249439915672559404971470720322088513750609468723118377721213429378987049 : Int) * (89608256504497760329609 : Int) * (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 : Int) = (517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841 : Int) * 612064733618306430486746286424971279456486352309679789570996638005387980293354252935240337911359772221168579242136728515625 * 3608772223349796396294025 := rfl
  have hBridge15 : (q11EdgeS004G026082P02LogP5 * (q11EdgeS004G026082P02LogY ^ 2)) = N3.frac (517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841) (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841 : Int) * 2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 = (517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841 : Int) * 2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 := rfl
  have hBridge19 : (q11EdgeS004G026082P02LogP5 * (q11EdgeS004G026082P02LogY ^ 2)) = q11EdgeS004G026082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02LogY ^ 2) 5 q11EdgeS004G026082P02LogP5 q11EdgeS004G026082P02LogP6 q11EdgeS004G026082P02LogP5_exact hBridge19
def q11EdgeS004G026082P02LogPositive : QI := ⟨((1174818541427 : Rat) / 1099511627776), ((293704635399 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082P02LogPositive_exact : logPos q11EdgeS004G026082P02LogArgument q11EdgeS004G026082P02LogK = q11EdgeS004G026082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P02LogArgument q11EdgeS004G026082P02LogK q11EdgeS004G026082P02LogDown q11EdgeS004G026082P02LogUp q11EdgeS004G026082P02LogY q11EdgeS004G026082P02LogH0 q11EdgeS004G026082P02LogP6 q11EdgeS004G026082P02LogPositive
    q11EdgeS004G026082P02LogDown_exact q11EdgeS004G026082P02LogUp_exact q11EdgeS004G026082P02LogY_exact q11EdgeS004G026082P02LogH0_exact q11EdgeS004G026082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P02LogDown = N3.frac (800165245629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P02LogUp = N3.frac (400082622815) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P02LogY = N3.frac (-299346382147) (1899676873405) := rfl
  have hBridge7 : q11EdgeS004G026082P02LogH0 = N3.frac (427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012) (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125) := rfl
  have hBridge8 : q11EdgeS004G026082P02LogP6 = N3.frac (517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841) (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (800165245629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800165245628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1899676873405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1899676873404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-299346382147 : Int) * 1 < (0 : Int) * 1899676873405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299346382146 rfl
  have hBridge16 : q11EdgeS004G026082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082P02LogY) = N3.frac (299346382147) (1899676873405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-299346382147) (1899676873405))
  have hInt18 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-299346382147 : Int) * (427724844430989586316823585304118961908405652211810288048679429991512957105681230254978838641099990373778201906252049441122012 : Int) * (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 : Int) = (-128037884734805133474973315181629447984582534778491338272886139588937570624459272616671993681256967898867030996047449860504047580605519764 : Int) * 1899676873405 * 424160860397486356327315176492505096663345042150608094172700670137733870343294497284121554172572322149269825414800752861328125 := rfl
  have hBridge22 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0) = N3.frac (-128037884734805133474973315181629447984582534778491338272886139588937570624459272616671993681256967898867030996047449860504047580605519764) (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-128037884734805133474973315181629447984582534778491338272886139588937570624459272616671993681256967898867030996047449860504047580605519764 : Int) * (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 : Int) = (-256075769469610266949946630363258895969165069556982676545772279177875141248918545233343987362513935797734061992094899721008095161211039528 : Int) * 1 * 805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) = N3.frac (-256075769469610266949946630363258895969165069556982676545772279177875141248918545233343987362513935797734061992094899721008095161211039528) (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4196010475453091442747382239038442072111760342765367230539493047111808740111682950873180220558000221130178329781482321889760657155565981783498596447803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299346382147 : Int) * (517711919912987070618719442968960647321275515277773574125622669288975443082585216145759792920133243575107761974597473405138533688782233841 : Int) * (4196010475453091442747382239038442072111760342765367230539493047111808740111682950873180220558000221130178329781482321889760657155565981783498596447803955078125 : Int) = (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627 : Int) * 1899676873405 * 2208802209573736568761196330408849251857042740217254263931603419704056877851741850069480090617421957965860037506130657989948451970040306289306640625 := rfl
  have hBridge32 : ((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) = N3.frac (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627) (4196010475453091442747382239038442072111760342765367230539493047111808740111682950873180220558000221130178329781482321889760657155565981783498596447803955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1899676873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-299346382147 : Int) * (-299346382147 : Int) * (3608772223349796396294025 : Int) = (89608256504497760329609 : Int) * 1899676873405 * 1899676873405 := rfl
  have hBridge37 : (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) = N3.frac (89608256504497760329609) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082P02LogY ^ 2) = (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogY) := pow_two q11EdgeS004G026082P02LogY
  have hBridge39 : (q11EdgeS004G026082P02LogY ^ 2) = N3.frac (89608256504497760329609) (3608772223349796396294025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3608772223349796396294025 - (89608256504497760329609 : Int) * 1) * (3608772223349796396294025 : Int) = (3519163966845298635964416 : Int) * 1 * 3608772223349796396294025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2)) = N3.frac (3519163966845298635964416) (3608772223349796396294025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4196010475453091442747382239038442072111760342765367230539493047111808740111682950873180220558000221130178329781482321889760657155565981783498596447803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3608772223349796396294025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4091820695741545760163299623078478996187993591445608453261275863178207053007678626963168763849837287968409141086721170429576752345153568434170311475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3519163966845298635964416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627 : Int) * 3608772223349796396294025 * (4091820695741545760163299623078478996187993591445608453261275863178207053007678626963168763849837287968409141086721170429576752345153568434170311475200000000000 : Int) = (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627 : Int) * 4196010475453091442747382239038442072111760342765367230539493047111808740111682950873180220558000221130178329781482321889760657155565981783498596447803955078125 * (3519163966845298635964416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))) = N3.frac (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627) (4091820695741545760163299623078478996187993591445608453261275863178207053007678626963168763849837287968409141086721170429576752345153568434170311475200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4091820695741545760163299623078478996187993591445608453261275863178207053007678626963168763849837287968409141086721170429576752345153568434170311475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627 : Int) * (2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 : Int) = (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627 : Int) * 1 * 4091820695741545760163299623078478996187993591445608453261275863178207053007678626963168763849837287968409141086721170429576752345153568434170311475200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2)))) = N3.frac (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627) (2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G026082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G026082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((400082622815 : Int) * 1099511627776 - (800165245629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G026082P02LogUp - q11EdgeS004G026082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (800165245629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (800165245629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (800165245629 : Int) = (1 : Int) * 1099511627776 * (800165245629 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082P02LogUp - q11EdgeS004G026082P02LogDown) / q11EdgeS004G026082P02LogDown) = N3.frac (1) (800165245629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (94521058071629707059772221293112864811942651962393555270335472439416582924477376282849198444931241352070251159103259036923222979173047430829334195077120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-256075769469610266949946630363258895969165069556982676545772279177875141248918545233343987362513935797734061992094899721008095161211039528 : Int) * 2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 - (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627 : Int) * 805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625) * (94521058071629707059772221293112864811942651962393555270335472439416582924477376282849198444931241352070251159103259036923222979173047430829334195077120000000000 : Int) = (-30039087363814383193182340306328243567577244147209748150904473408747760686600326859939600114291656982473836957603650121368752012163811744669270661427037341526689 : Int) * 805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 * 2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) = N3.frac (-30039087363814383193182340306328243567577244147209748150904473408747760686600326859939600114291656982473836957603650121368752012163811744669270661427037341526689) (94521058071629707059772221293112864811942651962393555270335472439416582924477376282849198444931241352070251159103259036923222979173047430829334195077120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (94521058071629707059772221293112864811942651962393555270335472439416582924477376282849198444931241352070251159103259036923222979173047430829334195077120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30039087363814383193182340306328243567577244147209748150904473408747760686600326859939600114291656982473836957603650121368752012163811744669270661427037341526689 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 94521058071629707059772221293112864811942651962393555270335472439416582924477376282849198444931241352070251159103259036923222979173047430829334195077120000000000) * (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 : Int) = (4931392697654863375435249819094359340609778944734004353544622580542005093019284885438801505462400242133537348456759032067719644152945918466494074055107947318438681306371 : Int) * 94521058071629707059772221293112864811942651962393555270335472439416582924477376282849198444931241352070251159103259036923222979173047430829334195077120000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) + ((q11EdgeS004G026082P02LogK : Rat) * L2.lo)) = N3.frac (4931392697654863375435249819094359340609778944734004353544622580542005093019284885438801505462400242133537348456759032067719644152945918466494074055107947318438681306371) (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-256075769469610266949946630363258895969165069556982676545772279177875141248918545233343987362513935797734061992094899721008095161211039528 : Int) * 2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 + (154975190220330086629701266106765466192439032279814745175546674945303843759098201793061205425137790981392840612753770580435268859077440138432301636627 : Int) * 805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625) * (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 : Int) = (-150195436747473378084119201508719232896560575355141907841247954772636239608271258482994631343064008005955525354614758243751518052657964510452575963179463351511771 : Int) * 805768577100671566909019833277287836445450607541375121457481809152198529525719344607841297982521520746765331647698901406647920035791015625 * 2045910347870772880081649811539239498093996795722804226630637931589103526503839313481584381924918643984204570543360585214788376172576784217085155737600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) = N3.frac (-150195436747473378084119201508719232896560575355141907841247954772636239608271258482994631343064008005955525354614758243751518052657964510452575963179463351511771) (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (800165245629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-150195436747473378084119201508719232896560575355141907841247954772636239608271258482994631343064008005955525354614758243751518052657964510452575963179463351511771 : Int) * 800165245629 + (1 : Int) * 472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000) * (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 : Int) = (-150195436746882743470906727673282634967371656100594826071029537771927475921901363029842673160499275023343366086565940307160420781157730916675057787333063351511771 : Int) * 472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 * 800165245629 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) + ((q11EdgeS004G026082P02LogUp - q11EdgeS004G026082P02LogDown) / q11EdgeS004G026082P02LogDown)) = N3.frac (-150195436746882743470906727673282634967371656100594826071029537771927475921901363029842673160499275023343366086565940307160420781157730916675057787333063351511771) (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-150195436746882743470906727673282634967371656100594826071029537771927475921901363029842673160499275023343366086565940307160420781157730916675057787333063351511771 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000) * (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 : Int) = (4931392698359835763091013339007199965034703620987764542329898516005240083876742170538894212886265316858677101248767066376352864770644750468842977859735426131231331130109 : Int) * 472605290358148535298861106465564324059713259811967776351677362197082914622386881414245992224656206760351255795516295184616114895865237154146670975385600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) + ((q11EdgeS004G026082P02LogUp - q11EdgeS004G026082P02LogDown) / q11EdgeS004G026082P02LogDown)) + ((q11EdgeS004G026082P02LogK : Rat) * L2.hi)) = N3.frac (4931392698359835763091013339007199965034703620987764542329898516005240083876742170538894212886265316858677101248767066376352864770644750468842977859735426131231331130109) (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1174818541427 : Int) * 4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 ≤ (4931392697654863375435249819094359340609778944734004353544622580542005093019284885438801505462400242133537348456759032067719644152945918466494074055107947318438681306371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1531297337771280220968502289592373180951442641607025416198869023452483553918335368407931214934071312228192601279079799206052337266445438293280520802568702010880369360896 rfl
  have hInt115 : (4931392697654863375435249819094359340609778944734004353544622580542005093019284885438801505462400242133537348456759032067719644152945918466494074055107947318438681306371 : Int) * 1099511627776 < ((1174818541427 : Int)+1) * 4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3083988700882514069059438203235403421194194661244222399735480216753404284190911520403064802884836956915862631099009020956214409763488518290183062941431297989119630639103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) + ((q11EdgeS004G026082P02LogK : Rat) * L2.lo))) = N3.frac (1174818541427) 1099511627776 := root129_rdn_cert (1174818541427 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1174818541596 : Int)-1) * 4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 < (4931392698359835763091013339007199965034703620987764542329898516005240083876742170538894212886265316858677101248767066376352864770644750468842977859735426131231331130109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288580332455676023761284100035098714446054574641196281730826069346664280357501876281408121791767477453908128115525183060605806474145409986597162563167082077408234307583 rfl
  have hInt119 : (4931392698359835763091013339007199965034703620987764542329898516005240083876742170538894212886265316858677101248767066376352864770644750468842977859735426131231331130109 : Int) * 1099511627776 ≤ (1174818541596 : Int) * 4615286038653794290027940492827776602145637302851247815934349240205887838109246888810996017818908269144055232378088820162266747029933956583463583744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3326705706198118266266656392792677887699582728210051534203523170859223557751745012529587896027140791690147104262563637101660940555788546596866421180832917922591765692416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) + ((q11EdgeS004G026082P02LogUp - q11EdgeS004G026082P02LogDown) / q11EdgeS004G026082P02LogDown)) + ((q11EdgeS004G026082P02LogK : Rat) * L2.hi))) = N3.frac (1174818541596) 1099511627776 := root129_rup_cert (1174818541596 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082P02LogPositive.lo = N3.frac (1174818541427) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G026082P02LogPositive.hi = N3.frac (293704635399) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1174818541427 : Int) * 1099511627776 = (1174818541427 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) + ((q11EdgeS004G026082P02LogK : Rat) * L2.lo))) = q11EdgeS004G026082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1174818541596 : Int) * 274877906944 = (293704635399 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082P02LogY * q11EdgeS004G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P02LogY) * q11EdgeS004G026082P02LogP6) / ((1 : Rat) - (q11EdgeS004G026082P02LogY ^ 2))))) + ((q11EdgeS004G026082P02LogUp - q11EdgeS004G026082P02LogDown) / q11EdgeS004G026082P02LogDown)) + ((q11EdgeS004G026082P02LogK : Rat) * L2.hi))) = q11EdgeS004G026082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082P02LogValue : QI := ⟨((1174818541427 : Rat) / 1099511627776), ((293704635399 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082P02LogValue_exact : logI q11EdgeS004G026082P02LogArgument = q11EdgeS004G026082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P02LogArgument q11EdgeS004G026082P02LogK q11EdgeS004G026082P02LogPositive q11EdgeS004G026082P02LogValue q11EdgeS004G026082P02LogK_exact q11EdgeS004G026082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P02LogArgument = N3.frac (105332052101620075452958962274619261720011961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (105332052101620075452958962274619261720011961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105332052101620075452958962274619261720011960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P02LogPositive.lo = N3.frac (1174818541427) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G026082P02LogPositive.hi = N3.frac (293704635399) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G026082P02LogValue.lo = N3.frac (1174818541427) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G026082P02LogValue.hi = N3.frac (293704635399) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1174818541427 : Int) * 1099511627776 = (1174818541427 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G026082P02LogPositive.lo = q11EdgeS004G026082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293704635399 : Int) * 274877906944 = (293704635399 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G026082P02LogPositive.hi = q11EdgeS004G026082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P02AtanMagnitude : Rat := ((8871824414767958821781 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082P02AtanReduced : Rat := ((5159727091150000000000 : Rat) / 8871824414767958821781)
def q11EdgeS004G026082P02AtanRatio : Rat := ((1447629767532041178219 : Rat) / 22903375920685917643562)
def q11EdgeS004G026082P02AtanDown : Rat := ((34747841707 : Rat) / 549755813888)
def q11EdgeS004G026082P02AtanUp : Rat := ((69495683415 : Rat) / 1099511627776)
def q11EdgeS004G026082P02AtanIndex : Nat := 2
theorem q11EdgeS004G026082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P02AtanArgument = q11EdgeS004G026082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P02AtanArgument = N3.frac (8871824414767958821781) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (8871824414767958821781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8871824414767958821781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P02AtanMagnitude = N3.frac (8871824414767958821781) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8871824414767958821781 : Int) * 5159727091150000000000 = (8871824414767958821781 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P02AtanArgument = q11EdgeS004G026082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P02AtanMagnitude = q11EdgeS004G026082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P02AtanMagnitude = N3.frac (8871824414767958821781) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (8871824414767958821781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3712097323617958821780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (8871824414767958821781 : Int) = (5159727091150000000000 : Int) * 1 * (8871824414767958821781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082P02AtanMagnitude) = N3.frac (5159727091150000000000) (8871824414767958821781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082P02AtanReduced = N3.frac (5159727091150000000000) (8871824414767958821781) := rfl
  have hInt14 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 8871824414767958821781 = (5159727091150000000000 : Int) * 8871824414767958821781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082P02AtanMagnitude) = q11EdgeS004G026082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082P02AtanIndex_exact : atIdx q11EdgeS004G026082P02AtanReduced = q11EdgeS004G026082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P02AtanReduced = N3.frac (5159727091150000000000) (8871824414767958821781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8871824414767958821781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8871824414767958821780 rfl
  have hInt12 : (1 : Int) * 8871824414767958821781 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32405992314432041178219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8871824414767958821781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8871824414767958821780 rfl
  have hInt24 : (3 : Int) * 8871824414767958821781 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14662343484896123534657 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8871824414767958821781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8871824414767958821780 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5159727091150000000000 : Int) * 8 < (5 : Int) * 8871824414767958821781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3081305344639794108904 rfl
  have hBridge37 : q11EdgeS004G026082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G026082P02AtanIndex]
theorem q11EdgeS004G026082P02AtanRatio_exact : (q11EdgeS004G026082P02AtanReduced - (q11EdgeS004G026082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P02AtanReduced * ((q11EdgeS004G026082P02AtanIndex : Rat) / 4)) = q11EdgeS004G026082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P02AtanReduced = N3.frac (5159727091150000000000) (8871824414767958821781) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G026082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17743648829535917643562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 2 - (1 : Int) * 8871824414767958821781) * (17743648829535917643562 : Int) = (1447629767532041178219 : Int) * 8871824414767958821781 * 2 := rfl
  have hBridge16 : (q11EdgeS004G026082P02AtanReduced - ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1447629767532041178219) (17743648829535917643562) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (8871824414767958821781 : Int) = (2579863545575000000000 : Int) * 8871824414767958821781 * 2 := rfl
  have hBridge22 : (q11EdgeS004G026082P02AtanReduced * ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2579863545575000000000) (8871824414767958821781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8871824414767958821781 + (2579863545575000000000 : Int) * 1) * (8871824414767958821781 : Int) = (11451687960342958821781 : Int) * 1 * 8871824414767958821781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P02AtanReduced * ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11451687960342958821781) (8871824414767958821781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17743648829535917643562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8871824414767958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22903375920685917643562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11451687960342958821781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1447629767532041178219 : Int) * 8871824414767958821781 * (22903375920685917643562 : Int) = (1447629767532041178219 : Int) * 17743648829535917643562 * (11451687960342958821781 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P02AtanReduced - ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P02AtanReduced * ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1447629767532041178219) (22903375920685917643562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P02AtanRatio = N3.frac (1447629767532041178219) (22903375920685917643562) := rfl
  have hInt35 : (22903375920685917643562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22903375920685917643562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1447629767532041178219 : Int) * 22903375920685917643562 = (1447629767532041178219 : Int) * 22903375920685917643562 := rfl
  have hBridge38 : ((q11EdgeS004G026082P02AtanReduced - ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P02AtanReduced * ((q11EdgeS004G026082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P02AtanDown_exact : rdn q11EdgeS004G026082P02AtanRatio = q11EdgeS004G026082P02AtanDown := by
  have hBridge1 : q11EdgeS004G026082P02AtanRatio = N3.frac (1447629767532041178219) (22903375920685917643562) := rfl
  have hInt2 : 0 < (22903375920685917643562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69495683414 : Int) * 22903375920685917643562 ≤ (1447629767532041178219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20327763814371959330276 rfl
  have hInt4 : (1447629767532041178219 : Int) * 1099511627776 < ((69495683414 : Int)+1) * 22903375920685917643562 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575612106313958313285 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P02AtanRatio) = N3.frac (69495683414) 1099511627776 := root129_rdn_cert (69495683414 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69495683414 : Int) * 549755813888 = (34747841707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P02AtanRatio) = q11EdgeS004G026082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P02AtanUp_exact : rup q11EdgeS004G026082P02AtanRatio = q11EdgeS004G026082P02AtanUp := by
  have hBridge1 : q11EdgeS004G026082P02AtanRatio = N3.frac (1447629767532041178219) (22903375920685917643562) := rfl
  have hInt2 : 0 < (22903375920685917643562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69495683415 : Int)-1) * 22903375920685917643562 < (1447629767532041178219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20327763814371959330275 rfl
  have hInt4 : (1447629767532041178219 : Int) * 1099511627776 ≤ (69495683415 : Int) * 22903375920685917643562 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2575612106313958313286 rfl
  have hBridge5 : (rup q11EdgeS004G026082P02AtanRatio) = N3.frac (69495683415) 1099511627776 := root129_rup_cert (69495683415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P02AtanUp = N3.frac (69495683415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69495683415 : Int) * 1099511627776 = (69495683415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P02AtanRatio) = q11EdgeS004G026082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P02AtanH0 : Rat := ((8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G026082P02AtanH1 : Rat := ((9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G026082P02AtanH2 : Rat := ((19077216546219471018564453469699581907463159180905712262280861362513445837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G026082P02AtanH3 : Rat := ((9015034536326456168346904275709508996610553187215 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G026082P02AtanH4 : Rat := ((3313679291410577672377343 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G026082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P02AtanP1 : Rat := ((1207412503294728673849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G026082P02AtanP2 : Rat := ((1457844953112443180682648459282790216474801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G026082P02AtanP3 : Rat := ((1760220224253081370941605788514687795027231146006992730456179049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G026082P02AtanP4 : Rat := ((2125311907315421655927575770959314161324856000446503320687928936497182810919467989601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G026082P02AtanP5 : Rat := ((2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G026082P02AtanP6 : Rat := ((3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G026082P02AtanH6_exact : hsum (-q11EdgeS004G026082P02AtanDown ^ 2) 6 0 = q11EdgeS004G026082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge8 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (-1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P02AtanH5_exact : hsum (-q11EdgeS004G026082P02AtanDown ^ 2) 5 1 = q11EdgeS004G026082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge8 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (-1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1207412503294728673849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH6)) = q11EdgeS004G026082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P02AtanDown ^ 2) 5 0 q11EdgeS004G026082P02AtanH6 q11EdgeS004G026082P02AtanH5 q11EdgeS004G026082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43a65064b4d9500a : q11EdgeS004G026082P02AtanH4 = N3.frac (3313679291410577672377343) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanH4_exact : hsum (-q11EdgeS004G026082P02AtanDown ^ 2) 4 2 = q11EdgeS004G026082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge8 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (-1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P02AtanH4 = N3.frac (3313679291410577672377343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43a65064b4d9500a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1207412503294728673849 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1207412503294728673849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH5) = N3.frac (-1207412503294728673849) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1207412503294728673849 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313679291410577672377343 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH5)) = N3.frac (3313679291410577672377343) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313679291410577672377343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313679291410577672377343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH5)) = q11EdgeS004G026082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P02AtanDown ^ 2) 4 1 q11EdgeS004G026082P02AtanH5 q11EdgeS004G026082P02AtanH4 q11EdgeS004G026082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_afc01e3ec7c4a6a3 : q11EdgeS004G026082P02AtanH3 = N3.frac (9015034536326456168346904275709508996610553187215) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanH3_exact : hsum (-q11EdgeS004G026082P02AtanDown ^ 2) 3 3 = q11EdgeS004G026082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge8 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (-1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P02AtanH3 = N3.frac (9015034536326456168346904275709508996610553187215) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_afc01e3ec7c4a6a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P02AtanH4 = N3.frac (3313679291410577672377343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43a65064b4d9500a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1207412503294728673849 : Int) * (3313679291410577672377343 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4000977808357948291199375246070312501504203207 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH4) = N3.frac (-4000977808357948291199375246070312501504203207) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4000977808357948291199375246070312501504203207 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9015034536326456168346904275709508996610553187215 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH4)) = N3.frac (9015034536326456168346904275709508996610553187215) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9015034536326456168346904275709508996610553187215 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9015034536326456168346904275709508996610553187215 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH4)) = q11EdgeS004G026082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P02AtanDown ^ 2) 3 2 q11EdgeS004G026082P02AtanH4 q11EdgeS004G026082P02AtanH3 q11EdgeS004G026082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1aaf9c4934dca85 : q11EdgeS004G026082P02AtanH2 = N3.frac (19077216546219471018564453469699581907463159180905712262280861362513445837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanH2_exact : hsum (-q11EdgeS004G026082P02AtanDown ^ 2) 2 4 = q11EdgeS004G026082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge8 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (-1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P02AtanH2 = N3.frac (19077216546219471018564453469699581907463159180905712262280861362513445837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1aaf9c4934dca85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P02AtanH3 = N3.frac (9015034536326456168346904275709508996610553187215) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_afc01e3ec7c4a6a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1207412503294728673849 : Int) * (9015034536326456168346904275709508996610553187215 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10884865416794360040937956106466529346262977990119853725931157171640535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH3) = N3.frac (-10884865416794360040937956106466529346262977990119853725931157171640535) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10884865416794360040937956106466529346262977990119853725931157171640535 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19077216546219471018564453469699581907463159180905712262280861362513445837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH3)) = N3.frac (19077216546219471018564453469699581907463159180905712262280861362513445837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19077216546219471018564453469699581907463159180905712262280861362513445837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19077216546219471018564453469699581907463159180905712262280861362513445837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH3)) = q11EdgeS004G026082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P02AtanDown ^ 2) 2 3 q11EdgeS004G026082P02AtanH3 q11EdgeS004G026082P02AtanH2 q11EdgeS004G026082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c3027cd2a55c6fa2 : q11EdgeS004G026082P02AtanH1 = N3.frac (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanH1_exact : hsum (-q11EdgeS004G026082P02AtanDown ^ 2) 1 5 = q11EdgeS004G026082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge8 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (-1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P02AtanH1 = N3.frac (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c3027cd2a55c6fa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P02AtanH2 = N3.frac (19077216546219471018564453469699581907463159180905712262280861362513445837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1aaf9c4934dca85
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1207412503294728673849 : Int) * (19077216546219471018564453469699581907463159180905712262280861362513445837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-23034069785966469423258330938480797479799631886921166590810656964479165942554111143970299816613 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH2) = N3.frac (-23034069785966469423258330938480797479799631886921166590810656964479165942554111143970299816613) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-23034069785966469423258330938480797479799631886921166590810656964479165942554111143970299816613 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH2)) = N3.frac (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH2)) = q11EdgeS004G026082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P02AtanDown ^ 2) 1 4 q11EdgeS004G026082P02AtanH2 q11EdgeS004G026082P02AtanH1 q11EdgeS004G026082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b261e94f4e637054 : q11EdgeS004G026082P02AtanH0 = N3.frac (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanH0_exact : hsum (-q11EdgeS004G026082P02AtanDown ^ 2) 0 6 = q11EdgeS004G026082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge8 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (-1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P02AtanH0 = N3.frac (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b261e94f4e637054
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P02AtanH1 = N3.frac (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c3027cd2a55c6fa2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1207412503294728673849 : Int) * (9613938689935327066382406007443678157075371162339383322818693472077176237481820245404940678354267 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-11607989780136857561894659342460770187640567140567806612296719839509284557762186463354126041193041341324168572720463683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH1) = N3.frac (-11607989780136857561894659342460770187640567140567806612296719839509284557762186463354126041193041341324168572720463683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-11607989780136857561894659342460770187640567140567806612296719839509284557762186463354126041193041341324168572720463683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH1)) = N3.frac (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P02AtanDown ^ 2)) * q11EdgeS004G026082P02AtanH1)) = q11EdgeS004G026082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P02AtanDown ^ 2) 0 5 q11EdgeS004G026082P02AtanH1 q11EdgeS004G026082P02AtanH0 q11EdgeS004G026082P02AtanH1_exact hBridge33
theorem q11EdgeS004G026082P02AtanP0_exact : (q11EdgeS004G026082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df835c21e6ca4562 : q11EdgeS004G026082P02AtanP1 = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanP1_exact : (q11EdgeS004G026082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P02AtanP1 = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df835c21e6ca4562
  have hBridge2 : q11EdgeS004G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge10 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1207412503294728673849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02AtanP0 * (q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1207412503294728673849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1207412503294728673849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P02AtanP0 * (q11EdgeS004G026082P02AtanDown ^ 2)) = q11EdgeS004G026082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02AtanDown ^ 2) 0 q11EdgeS004G026082P02AtanP0 q11EdgeS004G026082P02AtanP1 q11EdgeS004G026082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62192438937ea672 : q11EdgeS004G026082P02AtanP2 = N3.frac (1457844953112443180682648459282790216474801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanP2_exact : (q11EdgeS004G026082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P02AtanP2 = N3.frac (1457844953112443180682648459282790216474801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62192438937ea672
  have hBridge2 : q11EdgeS004G026082P02AtanP1 = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df835c21e6ca4562
  have hBridge3 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge10 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1207412503294728673849 : Int) * (1207412503294728673849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1457844953112443180682648459282790216474801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02AtanP1 * (q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (1457844953112443180682648459282790216474801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1457844953112443180682648459282790216474801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1457844953112443180682648459282790216474801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P02AtanP1 * (q11EdgeS004G026082P02AtanDown ^ 2)) = q11EdgeS004G026082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02AtanDown ^ 2) 1 q11EdgeS004G026082P02AtanP1 q11EdgeS004G026082P02AtanP2 q11EdgeS004G026082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_75f874c95d05f6f8 : q11EdgeS004G026082P02AtanP3 = N3.frac (1760220224253081370941605788514687795027231146006992730456179049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanP3_exact : (q11EdgeS004G026082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P02AtanP3 = N3.frac (1760220224253081370941605788514687795027231146006992730456179049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75f874c95d05f6f8
  have hBridge2 : q11EdgeS004G026082P02AtanP2 = N3.frac (1457844953112443180682648459282790216474801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62192438937ea672
  have hBridge3 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge10 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1457844953112443180682648459282790216474801 : Int) * (1207412503294728673849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1760220224253081370941605788514687795027231146006992730456179049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02AtanP2 * (q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (1760220224253081370941605788514687795027231146006992730456179049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1760220224253081370941605788514687795027231146006992730456179049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1760220224253081370941605788514687795027231146006992730456179049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P02AtanP2 * (q11EdgeS004G026082P02AtanDown ^ 2)) = q11EdgeS004G026082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02AtanDown ^ 2) 2 q11EdgeS004G026082P02AtanP2 q11EdgeS004G026082P02AtanP3 q11EdgeS004G026082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f17fd5df81324767 : q11EdgeS004G026082P02AtanP4 = N3.frac (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanP4_exact : (q11EdgeS004G026082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P02AtanP4 = N3.frac (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f17fd5df81324767
  have hBridge2 : q11EdgeS004G026082P02AtanP3 = N3.frac (1760220224253081370941605788514687795027231146006992730456179049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75f874c95d05f6f8
  have hBridge3 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge10 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1760220224253081370941605788514687795027231146006992730456179049 : Int) * (1207412503294728673849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02AtanP3 * (q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P02AtanP3 * (q11EdgeS004G026082P02AtanDown ^ 2)) = q11EdgeS004G026082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02AtanDown ^ 2) 3 q11EdgeS004G026082P02AtanP3 q11EdgeS004G026082P02AtanP4 q11EdgeS004G026082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1971a49ee0c7d4b0 : q11EdgeS004G026082P02AtanP5 = N3.frac (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanP5_exact : (q11EdgeS004G026082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P02AtanP5 = N3.frac (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1971a49ee0c7d4b0
  have hBridge2 : q11EdgeS004G026082P02AtanP4 = N3.frac (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f17fd5df81324767
  have hBridge3 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge10 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2125311907315421655927575770959314161324856000446503320687928936497182810919467989601 : Int) * (1207412503294728673849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02AtanP4 * (q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P02AtanP4 * (q11EdgeS004G026082P02AtanDown ^ 2)) = q11EdgeS004G026082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02AtanDown ^ 2) 4 q11EdgeS004G026082P02AtanP4 q11EdgeS004G026082P02AtanP5 q11EdgeS004G026082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_61d080878657d3ef : q11EdgeS004G026082P02AtanP6 = N3.frac (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanP6_exact : (q11EdgeS004G026082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P02AtanP6 = N3.frac (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_61d080878657d3ef
  have hBridge2 : q11EdgeS004G026082P02AtanP5 = N3.frac (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1971a49ee0c7d4b0
  have hBridge3 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34747841707 : Int) * (34747841707 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1207412503294728673849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P02AtanDown ^ 2) = (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanDown) := pow_two q11EdgeS004G026082P02AtanDown
  have hBridge10 : (q11EdgeS004G026082P02AtanDown ^ 2) = N3.frac (1207412503294728673849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2566128170293807632042482074733930199652892608915522145922112034677719612017018201939334298214708852644249 : Int) * (1207412503294728673849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P02AtanP5 * (q11EdgeS004G026082P02AtanDown ^ 2)) = N3.frac (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P02AtanP5 * (q11EdgeS004G026082P02AtanDown ^ 2)) = q11EdgeS004G026082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P02AtanDown ^ 2) 5 q11EdgeS004G026082P02AtanP5 q11EdgeS004G026082P02AtanP6 q11EdgeS004G026082P02AtanP5_exact hBridge19
def q11EdgeS004G026082P02AtanSeries : QI := ⟨((1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453 : Rat) / (45045 * 2 ^ 507)), ((1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G026082P02AtanShifted : QI := ⟨((948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G026082P02AtanPositive : QI := ⟨((375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G026082P02AtanValue : QI := ⟨((1147919529197 : Rat) / 1099511627776), ((1147919529199 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d05c261093a45580 : q11EdgeS004G026082P02AtanSeries.lo = N3.frac (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_706cec3a6e70bd46 : q11EdgeS004G026082P02AtanSeries.hi = N3.frac (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanSeries_exact : atser q11EdgeS004G026082P02AtanRatio = q11EdgeS004G026082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P02AtanRatio q11EdgeS004G026082P02AtanDown q11EdgeS004G026082P02AtanUp q11EdgeS004G026082P02AtanH0 q11EdgeS004G026082P02AtanP6 q11EdgeS004G026082P02AtanSeries
    q11EdgeS004G026082P02AtanDown_exact q11EdgeS004G026082P02AtanUp_exact q11EdgeS004G026082P02AtanH0_exact q11EdgeS004G026082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P02AtanDown = N3.frac (34747841707) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G026082P02AtanUp = N3.frac (69495683415) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082P02AtanH0 = N3.frac (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b261e94f4e637054
  have hBridge7 : q11EdgeS004G026082P02AtanP6 = N3.frac (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_61d080878657d3ef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34747841707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34747841707 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34747841707 : Int) * (8726180904332302852553105273265387027226842413477849646471916825486021975489459238723873558642085851163953654557719052477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (303215952770384970047299862846732647424169619364962162866352076872858234945431163474205883097577981024549423292855780730448822258239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanH0) = N3.frac (303215952770384970047299862846732647424169619364962162866352076872858234945431163474205883097577981024549423292855780730448822258239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34747841707 : Int) * (3098375237869568070962171044275723422506874153388319548502234170975662978303424227157365657838044524850153082050726864746544401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (107661852314380223242254862631551725948181144201306965374089341908908710919467560461332952457674294991911147189816840040505323521195132507 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanP6) = N3.frac (107661852314380223242254862631551725948181144201306965374089341908908710919467560461332952457674294991911147189816840040505323521195132507) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (107661852314380223242254862631551725948181144201306965374089341908908710919467560461332952457674294991911147189816840040505323521195132507 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (107661852314380223242254862631551725948181144201306965374089341908908710919467560461332952457674294991911147189816840040505323521195132507 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanP6) / (13 : Rat)) = N3.frac (107661852314380223242254862631551725948181144201306965374089341908908710919467560461332952457674294991911147189816840040505323521195132507) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((303215952770384970047299862846732647424169619364962162866352076872858234945431163474205883097577981024549423292855780730448822258239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (107661852314380223242254862631551725948181144201306965374089341908908710919467560461332952457674294991911147189816840040505323521195132507 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanH0) - ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanP6) / (13 : Rat))) = N3.frac (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((303215952770384970047299862846732647424169619364962162866352076872858234945431163474205883097577981024549423292855780730448822258239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (107661852314380223242254862631551725948181144201306965374089341908908710919467560461332952457674294991911147189816840040505323521195132507 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1191338181225297476971694051490578435292080596955387967195289279217746749623583844259480782902473101782945966622456110357696056948157481494973206948899734963 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanH0) + ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanP6) / (13 : Rat))) = N3.frac (1191338181225297476971694051490578435292080596955387967195289279217746749623583844259480782902473101782945966622456110357696056948157481494973206948899734963) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((69495683415 : Int) * 549755813888 - (34747841707 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G026082P02AtanUp - q11EdgeS004G026082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1191338181225297476971694051490578435292080596955387967195289279217746749623583844259480782902473101782945966622456110357696056948157481494973206948899734963 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanH0) + ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P02AtanUp - q11EdgeS004G026082P02AtanDown)) = N3.frac (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082P02AtanSeries.lo = N3.frac (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d05c261093a45580
  have hBridge52 : q11EdgeS004G026082P02AtanSeries.hi = N3.frac (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_706cec3a6e70bd46
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanH0) - ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanP6) / (13 : Rat))) = q11EdgeS004G026082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanH0) + ((q11EdgeS004G026082P02AtanDown * q11EdgeS004G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P02AtanUp - q11EdgeS004G026082P02AtanDown)) = q11EdgeS004G026082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6560784b88de8d01 : q11EdgeS004G026082P02AtanShifted.lo = N3.frac (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3be5e4fe1341c34 : q11EdgeS004G026082P02AtanShifted.hi = N3.frac (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanShifted_exact : atanS q11EdgeS004G026082P02AtanReduced = q11EdgeS004G026082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P02AtanReduced q11EdgeS004G026082P02AtanRatio q11EdgeS004G026082P02AtanIndex q11EdgeS004G026082P02AtanSeries q11EdgeS004G026082P02AtanShifted
    q11EdgeS004G026082P02AtanIndex_exact q11EdgeS004G026082P02AtanRatio_exact q11EdgeS004G026082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P02AtanSeries.lo = N3.frac (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d05c261093a45580
  have hBridge9 : q11EdgeS004G026082P02AtanSeries.hi = N3.frac (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_706cec3a6e70bd46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1191338181225296730875057512835631366465882560301927146299959964160476707184444415522114110992279104745585434939591816413446031517456000793081205066631461453 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G026082P02AtanSeries.lo) = N3.frac (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1191338181242462902197400090316577464493256521789670877758807788188749035420254360613867543444260112087205609669440290547193586407181584774327887223755916723 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G026082P02AtanSeries.hi) = N3.frac (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P02AtanShifted.lo = N3.frac (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6560784b88de8d01
  have hBridge21 : q11EdgeS004G026082P02AtanShifted.hi = N3.frac (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3be5e4fe1341c34
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G026082P02AtanSeries.lo) = q11EdgeS004G026082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G026082P02AtanSeries.hi) = q11EdgeS004G026082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d1ea0810aef42cb9 : q11EdgeS004G026082P02AtanPositive.lo = N3.frac (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df4fbf6c89690571 : q11EdgeS004G026082P02AtanPositive.hi = N3.frac (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P02AtanPositive_exact : atanP q11EdgeS004G026082P02AtanMagnitude = q11EdgeS004G026082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P02AtanMagnitude q11EdgeS004G026082P02AtanReduced q11EdgeS004G026082P02AtanShifted q11EdgeS004G026082P02AtanPositive
    q11EdgeS004G026082P02AtanReduced_exact q11EdgeS004G026082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P02AtanMagnitude = N3.frac (8871824414767958821781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (8871824414767958821781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3712097323617958821780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082P02AtanShifted.lo = N3.frac (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6560784b88de8d01
  have hBridge24 : q11EdgeS004G026082P02AtanShifted.hi = N3.frac (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3be5e4fe1341c34
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (189629184128907615258776741437614624650606102221674918952624256906839031829762815852407698839996460759994299518869049894872124189118227645188362761638733934863775641304743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P02AtanShifted.hi) = N3.frac (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (948145920642900982621969018876274135199153518871843868373547953648149170162186393035168205651518556422272223712683121093882539118656237490442547503583754948647953114662589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P02AtanShifted.lo) = N3.frac (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082P02AtanPositive.lo = N3.frac (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ea0810aef42cb9
  have hBridge46 : q11EdgeS004G026082P02AtanPositive.hi = N3.frac (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df4fbf6c89690571
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P02AtanShifted.hi) = q11EdgeS004G026082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P02AtanShifted.lo) = q11EdgeS004G026082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082P02AtanValue_exact : atanI q11EdgeS004G026082P02AtanArgument = q11EdgeS004G026082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P02AtanArgument q11EdgeS004G026082P02AtanMagnitude q11EdgeS004G026082P02AtanPositive q11EdgeS004G026082P02AtanValue
    q11EdgeS004G026082P02AtanMagnitude_exact q11EdgeS004G026082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P02AtanArgument = N3.frac (8871824414767958821781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (8871824414767958821781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8871824414767958821781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P02AtanPositive.lo = N3.frac (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ea0810aef42cb9
  have hBridge10 : q11EdgeS004G026082P02AtanPositive.hi = N3.frac (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df4fbf6c89690571
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1147919529197 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 272230051750873522826174947852347779235786974028625885503076889035757139749635906024918438232772477239470212917179849692141269091257611734764550817836473553964986875772928 rfl
  have hInt13 : (375834023353038110570641437953630454864272628587210006777057928802941660411074626838232094805020320282160896428344160417877612516441637965336631671432919974889274156843353 : Int) * 1099511627776 < ((1147919529197 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87755006678525184534040213020697151944873770512413795752476967594834527386713130412378684103214712113219461610471379308371893313794652742987362085638726446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P02AtanPositive.lo) = N3.frac (1147919529197) 1099511627776 := root129_rdn_cert (1147919529197 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1147919529199 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1361228504531275856858251784487895449766328370178238396910863026426158751849570306147011062634448915308518517746259509173593329913833777302730341359994416577758799956279295 rfl
  have hInt17 : (1879170116766827646534121504540686230059245514194406883554379493514280283073389666833795554251974074699436184081782610203683386272334371287195253721900821212061093698664771 : Int) * 1099511627776 ≤ (1147919529199 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 438696787615717679942824019877329206136975352526960009366906256726799583832174876039474549045487031454929854891996635828972482111427545086029223157381583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G026082P02AtanPositive.hi) = N3.frac (1147919529199) 1099511627776 := root129_rup_cert (1147919529199 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P02AtanValue.lo = N3.frac (1147919529197) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G026082P02AtanValue.hi = N3.frac (1147919529199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1147919529197 : Int) * 1099511627776 = (1147919529197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P02AtanPositive.lo) = q11EdgeS004G026082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1147919529199 : Int) * 1099511627776 = (1147919529199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P02AtanPositive.hi) = q11EdgeS004G026082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P02 : EV := ⟨⟨((229358400989 : Rat) / 1099511627776), ((57339600279 : Rat) / 274877906944)⟩, ⟨((1174818541427 : Rat) / 2199023255552), ((293704635399 : Rat) / 549755813888)⟩, ⟨((1147919529197 : Rat) / 1099511627776), ((1147919529199 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082P02AtU_exact : edge q11EdgeS004G026082P02U q11EdgeS004G026082Y = q11EdgeS004G026082P02 := by
  refine q11Edge082_exact q11EdgeS004G026082P02U q11EdgeS004G026082Y q11EdgeS004G026082P02LogArgument q11EdgeS004G026082P02AtanArgument q11EdgeS004G026082P02LogValue q11EdgeS004G026082P02AtanValue q11EdgeS004G026082P02
    q11EdgeS004G026082P02LogArgument_exact q11EdgeS004G026082P02AtanArgument_exact q11EdgeS004G026082P02LogValue_exact q11EdgeS004G026082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P02U = N3.frac (8871824414767958821781) (6015342333485144845000) := rfl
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
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (8871824414767958821781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8871824414767958821781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P02LogValue.lo = N3.frac (1174818541427) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G026082P02LogValue.hi = N3.frac (293704635399) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1174818541427 : Int) * (2199023255552 : Int) = (1174818541427 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.lo) = N3.frac (1174818541427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293704635399 : Int) * (549755813888 : Int) = (293704635399 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.hi) = N3.frac (293704635399) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P02AtanValue.lo = N3.frac (1147919529197) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082P02AtanValue.hi = N3.frac (1147919529199) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1174818541427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1024204714125 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1024204714125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (105823021451522141434257363435520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8871824414767958821781 : Int) * (-1024204714125 : Int) * (105823021451522141434257363435520 : Int) = (-72692515107956901546175847426853 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.lo) - (1 : Rat))) = N3.frac (-72692515107956901546175847426853) (105823021451522141434257363435520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (1147919529197 : Int) * (10334279438625209124439195648 : Int) = (9254611708215491102041484375 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.lo) = N3.frac (9254611708215491102041484375) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (105823021451522141434257363435520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (105823021451522141434257363435520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-72692515107956901546175847426853 : Int) * 10334279438625209124439195648 + (9254611708215491102041484375 : Int) * 105823021451522141434257363435520) * (105823021451522141434257363435520 : Int) = (22074708784169727338728952573147 : Int) * 105823021451522141434257363435520 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.lo)) = N3.frac (22074708784169727338728952573147) (105823021451522141434257363435520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293704635399 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-256051178489 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.hi) - (1 : Rat)) = N3.frac (-256051178489) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8871824414767958821781 : Int) * (-256051178489 : Int) * (3306969420360066919820542607360000 : Int) = (-2271641096748818591794048971868909 : Int) * 6015342333485144845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.hi) - (1 : Rat))) = N3.frac (-2271641096748818591794048971868909) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (1147919529199 : Int) * (10334279438625209124439195648 : Int) = (9254611708231615249201328125 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.hi) = N3.frac (9254611708231615249201328125) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2271641096748818591794048971868909 : Int) * 10334279438625209124439195648 + (9254611708231615249201328125 : Int) * 3306969420360066919820542607360000) * (3306969420360066919820542607360000 : Int) = (689834649885298287950376028131091 : Int) * 3306969420360066919820542607360000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.hi)) = N3.frac (689834649885298287950376028131091) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (105823021451522141434257363435520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (229358400989 : Int) * 105823021451522141434257363435520 ≤ (22074708784169727338728952573147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17858627377587226290458871201792 rfl
  have hInt80 : (22074708784169727338728952573147 : Int) * 1099511627776 < ((229358400989 : Int)+1) * 105823021451522141434257363435520 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87964394073934915143798492233727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.lo))) = N3.frac (229358400989) 1099511627776 := root129_rdn_cert (229358400989 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3306969420360066919820542607360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((229358401116 : Int)-1) * 3306969420360066919820542607360000 < (689834649885298287950376028131091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1688095951181358245882601318383615 rfl
  have hInt84 : (689834649885298287950376028131091 : Int) * 1099511627776 ≤ (229358401116 : Int) * 3306969420360066919820542607360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1618873469178708673937941288976384 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.hi))) = N3.frac (229358401116) 1099511627776 := root129_rup_cert (229358401116 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P02.g.lo = N3.frac (229358400989) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (229358400989 : Int) * 1099511627776 = (229358400989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.lo))) = q11EdgeS004G026082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P02.g.hi = N3.frac (57339600279) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (229358401116 : Int) * 274877906944 = (57339600279 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P02AtanValue.hi))) = q11EdgeS004G026082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P02.l.lo = N3.frac (1174818541427) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1174818541427 : Int) * 2199023255552 = (1174818541427 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.lo) = q11EdgeS004G026082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P02.l.hi = N3.frac (293704635399) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293704635399 : Int) * 549755813888 = (293704635399 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P02LogValue.hi) = q11EdgeS004G026082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P02.a.lo = N3.frac (1147919529197) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1147919529197 : Int) * 1099511627776 = (1147919529197 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082P02AtanValue.lo = q11EdgeS004G026082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P02.a.hi = N3.frac (1147919529199) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1147919529199 : Int) * 1099511627776 = (1147919529199 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082P02AtanValue.hi = q11EdgeS004G026082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P02_exact : edge (q11EdgeS004G026082X - pinnedEdge 2) q11EdgeS004G026082Y = q11EdgeS004G026082P02 := by
  rw [q11EdgeS004G026082P02U_exact]
  exact q11EdgeS004G026082P02AtU_exact

end Li2Lean.P0.Q11Data
end
