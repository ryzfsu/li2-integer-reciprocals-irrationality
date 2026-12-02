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
def q11EdgeS004G026082E2U : Rat := ((-151189085459758445719 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082E2LogArgument : Rat := ((26645641794709398550992433382639950669426961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082E2AtanArgument : Rat := ((-151189085459758445719 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082E2U_exact : q11EdgeS004G026082X - 2 = q11EdgeS004G026082E2U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 1 - (2 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (-151189085459758445719 : Int) * 6015342333485144845000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082X - (2 : Rat)) = N3.frac (-151189085459758445719) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082E2U = N3.frac (-151189085459758445719) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-151189085459758445719 : Int) * 6015342333485144845000 = (-151189085459758445719 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X - (2 : Rat)) = q11EdgeS004G026082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082E2LogArgument_exact : q11EdgeS004G026082E2U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082E2LogArgument := by
  have hBridge1 : q11EdgeS004G026082E2U = N3.frac (-151189085459758445719) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151189085459758445719 : Int) * (-151189085459758445719 : Int) * (36184343389018507536765812290630074025000000 : Int) = (22858139562158142669933382639950669426961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082E2U * q11EdgeS004G026082E2U) = N3.frac (22858139562158142669933382639950669426961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2U ^ 2) = (q11EdgeS004G026082E2U * q11EdgeS004G026082E2U) := pow_two q11EdgeS004G026082E2U
  have hBridge8 : (q11EdgeS004G026082E2U ^ 2) = N3.frac (22858139562158142669933382639950669426961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22858139562158142669933382639950669426961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (26645641794709398550992433382639950669426961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082E2U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082E2LogArgument = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26645641794709398550992433382639950669426961 : Int) * 36184343389018507536765812290630074025000000 = (26645641794709398550992433382639950669426961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082E2U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082E2AtanArgument_exact : q11EdgeS004G026082E2U / q11EdgeS004G026082Y = q11EdgeS004G026082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G026082E2U = N3.frac (-151189085459758445719) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151189085459758445719 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (-151189085459758445719 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082E2U / q11EdgeS004G026082Y) = N3.frac (-151189085459758445719) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082E2AtanArgument = N3.frac (-151189085459758445719) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-151189085459758445719 : Int) * 5159727091150000000000 = (-151189085459758445719 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082E2U / q11EdgeS004G026082Y) = q11EdgeS004G026082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082E2LogK : Int := 0
def q11EdgeS004G026082E2LogDown : Rat := ((202416226459 : Rat) / 274877906944)
def q11EdgeS004G026082E2LogUp : Rat := ((809664905837 : Rat) / 1099511627776)
def q11EdgeS004G026082E2LogY : Rat := ((-72461680485 : Rat) / 477294133403)
theorem q11EdgeS004G026082E2LogK_exact : logRed q11EdgeS004G026082E2LogArgument = q11EdgeS004G026082E2LogK := by
  have hBridge1 : q11EdgeS004G026082E2LogArgument = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14566112696788330668911641783569852989838641 : Int) * 26645641794709398550992433382639950669426961 + (-10726280620523321207385786770244250593782133 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082E2LogArgument.num = (26645641794709398550992433382639950669426961 : Int) ∧ q11EdgeS004G026082E2LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (14566112696788330668911641783569852989838641) (-10726280620523321207385786770244250593782133) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26645641794709398550992433382639950669426961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26645641794709398550992433382639950669426961 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26645641794709398550992433382639950669426961 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26645641794709398550992433382639950669426961 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (26645641794709398550992433382639950669426961 : Int) * 36184343389018507536765812290630074025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082E2LogArgument / pow2z (0 : Int)) = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26645641794709398550992433382639950669426961 : Int) * 3 ≤ (4 : Int) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64800448171945834494085949014600444091719117 rfl
  have hBridge42 : (q11EdgeS004G026082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt45 : (2 : Int) * 36184343389018507536765812290630074025000000 ≤ (26645641794709398550992433382639950669426961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7568238606091180579445675566659703958280883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G026082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26645641794709398550992433382639950669426961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G026082E2LogDown_exact : rdn (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK) = q11EdgeS004G026082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G026082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G026082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogArgument = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26645641794709398550992433382639950669426961 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (26645641794709398550992433382639950669426961 : Int) * 36184343389018507536765812290630074025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK) = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (36184343389018507536765812290630074025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (809664905836 : Int) * 36184343389018507536765812290630074025000000 ≤ (26645641794709398550992433382639950669426961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29989804470878452528643670108644256350868736 rfl
  have hInt18 : (26645641794709398550992433382639950669426961 : Int) * 1099511627776 < ((809664905836 : Int)+1) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6194538918140055008122142181985817674131263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK)) = N3.frac (809664905836) 1099511627776 := root129_rdn_cert (809664905836 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082E2LogDown = N3.frac (202416226459) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809664905836 : Int) * 274877906944 = (202416226459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK)) = q11EdgeS004G026082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082E2LogUp_exact : rup (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK) = q11EdgeS004G026082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G026082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G026082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogArgument = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26645641794709398550992433382639950669426961 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (26645641794709398550992433382639950669426961 : Int) * 36184343389018507536765812290630074025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK) = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (36184343389018507536765812290630074025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((809664905837 : Int)-1) * 36184343389018507536765812290630074025000000 < (26645641794709398550992433382639950669426961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29989804470878452528643670108644256350868735 rfl
  have hInt18 : (26645641794709398550992433382639950669426961 : Int) * 1099511627776 ≤ (809664905837 : Int) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6194538918140055008122142181985817674131264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK)) = N3.frac (809664905837) 1099511627776 := root129_rup_cert (809664905837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082E2LogUp = N3.frac (809664905837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809664905837 : Int) * 1099511627776 = (809664905837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082E2LogArgument / pow2z q11EdgeS004G026082E2LogK)) = q11EdgeS004G026082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082E2LogY_exact : logCoordinate q11EdgeS004G026082E2LogDown = q11EdgeS004G026082E2LogY := by
  have hBridge1 : q11EdgeS004G026082E2LogDown = N3.frac (202416226459) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((202416226459 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-72461680485 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082E2LogDown - (1 : Rat)) = N3.frac (-72461680485) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((202416226459 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (477294133403 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082E2LogDown + (1 : Rat)) = N3.frac (477294133403) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-72461680485 : Int) * 274877906944 * (477294133403 : Int) = (-72461680485 : Int) * 274877906944 * (477294133403 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082E2LogDown - (1 : Rat)) / (q11EdgeS004G026082E2LogDown + (1 : Rat))) = N3.frac (-72461680485) (477294133403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082E2LogDown = ((q11EdgeS004G026082E2LogDown - (1 : Rat)) / (q11EdgeS004G026082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082E2LogDown = N3.frac (-72461680485) (477294133403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt23 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-72461680485 : Int) * 477294133403 = (-72461680485 : Int) * 477294133403 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082E2LogDown = q11EdgeS004G026082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082E2LogH0 : Rat := ((47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548 : Rat) / 47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773)
def q11EdgeS004G026082E2LogH1 : Rat := ((210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077 : Rat) / 622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991)
def q11EdgeS004G026082E2LogH2 : Rat := ((925608764130902016992704661551960866145145680208008982561239002196205408 : Rat) / 4551738540163996421648416497395367965606878609553931908945925835580702665)
def q11EdgeS004G026082E2LogH3 : Rat := ((581296597686356161440626104353883214927169806791 : Rat) / 3996088616372110158865105554296063219391247840637)
def q11EdgeS004G026082E2LogH4 : Rat := ((2553162843838520432481524 : Rat) / 22553159288311155275680491)
def q11EdgeS004G026082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082E2LogP1 : Rat := ((5250695138710229835225 : Rat) / 227809689780920760360409)
def q11EdgeS004G026082E2LogP2 : Rat := ((27569799439675239729861323690943730650800625 : Rat) / 51897254758079352712533838367481340511574647281)
def q11EdgeS004G026082E2LogP3 : Rat := ((144760611893118799661794128559134242596859772139726159908077015625 : Rat) / 11822697506919471225060822071156799910667217167672550412846560611897929)
def q11EdgeS004G026082E2LogP4 : Rat := ((760093841143917162572498415577538942747070479430070896549979269099873071203953500390625 : Rat) / 2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961)
def q11EdgeS004G026082E2LogP5 : Rat := ((3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625 : Rat) / 613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049)
def q11EdgeS004G026082E2LogP6 : Rat := ((20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625 : Rat) / 139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041)
theorem q11EdgeS004G026082E2LogH6_exact : hsum (q11EdgeS004G026082E2LogY ^ 2) 6 0 = q11EdgeS004G026082E2LogH6 := by
  have hBridge1 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt2 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge6 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge8 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082E2LogH5_exact : hsum (q11EdgeS004G026082E2LogY ^ 2) 5 1 = q11EdgeS004G026082E2LogH5 := by
  have hBridge1 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt2 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge6 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge8 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5250695138710229835225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227809689780920760360409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH6)) = q11EdgeS004G026082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 5 0 q11EdgeS004G026082E2LogH6 q11EdgeS004G026082E2LogH5 q11EdgeS004G026082E2LogH6_exact hBridge32
theorem q11EdgeS004G026082E2LogH4_exact : hsum (q11EdgeS004G026082E2LogY ^ 2) 4 2 = q11EdgeS004G026082E2LogH4 := by
  have hBridge1 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt2 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge6 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge8 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogH4 = N3.frac (2553162843838520432481524) (22553159288311155275680491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2505906587590128363964499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5250695138710229835225 : Int) * (1 : Int) * (2505906587590128363964499 : Int) = (5250695138710229835225 : Int) * 227809689780920760360409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH5) = N3.frac (5250695138710229835225) (2505906587590128363964499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2505906587590128363964499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22553159288311155275680491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2505906587590128363964499 + (5250695138710229835225 : Int) * 9) * (22553159288311155275680491 : Int) = (2553162843838520432481524 : Int) * 9 * 2505906587590128363964499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH5)) = N3.frac (2553162843838520432481524) (22553159288311155275680491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22553159288311155275680491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22553159288311155275680491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2553162843838520432481524 : Int) * 22553159288311155275680491 = (2553162843838520432481524 : Int) * 22553159288311155275680491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH5)) = q11EdgeS004G026082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 4 1 q11EdgeS004G026082E2LogH5 q11EdgeS004G026082E2LogH4 q11EdgeS004G026082E2LogH5_exact hBridge32
theorem q11EdgeS004G026082E2LogH3_exact : hsum (q11EdgeS004G026082E2LogY ^ 2) 3 3 = q11EdgeS004G026082E2LogH3 := by
  have hBridge1 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt2 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge6 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge8 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogH3 = N3.frac (581296597686356161440626104353883214927169806791) (3996088616372110158865105554296063219391247840637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E2LogH4 = N3.frac (2553162843838520432481524) (22553159288311155275680491) := rfl
  have hInt19 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22553159288311155275680491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (570869802338872879837872222042294745627321120091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5250695138710229835225 : Int) * (2553162843838520432481524 : Int) * (570869802338872879837872222042294745627321120091 : Int) = (1489542192497611657536268901655495614264098100 : Int) * 227809689780920760360409 * 22553159288311155275680491 := rfl
  have hBridge23 : ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH4) = N3.frac (1489542192497611657536268901655495614264098100) (570869802338872879837872222042294745627321120091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (570869802338872879837872222042294745627321120091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3996088616372110158865105554296063219391247840637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 570869802338872879837872222042294745627321120091 + (1489542192497611657536268901655495614264098100 : Int) * 7) * (3996088616372110158865105554296063219391247840637 : Int) = (581296597686356161440626104353883214927169806791 : Int) * 7 * 570869802338872879837872222042294745627321120091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH4)) = N3.frac (581296597686356161440626104353883214927169806791) (3996088616372110158865105554296063219391247840637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3996088616372110158865105554296063219391247840637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3996088616372110158865105554296063219391247840637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (581296597686356161440626104353883214927169806791 : Int) * 3996088616372110158865105554296063219391247840637 = (581296597686356161440626104353883214927169806791 : Int) * 3996088616372110158865105554296063219391247840637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH4)) = q11EdgeS004G026082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 3 2 q11EdgeS004G026082E2LogH4 q11EdgeS004G026082E2LogH3 q11EdgeS004G026082E2LogH4_exact hBridge32
theorem q11EdgeS004G026082E2LogH2_exact : hsum (q11EdgeS004G026082E2LogY ^ 2) 2 4 = q11EdgeS004G026082E2LogH2 := by
  have hBridge1 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt2 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge6 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge8 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogH2 = N3.frac (925608764130902016992704661551960866145145680208008982561239002196205408) (4551738540163996421648416497395367965606878609553931908945925835580702665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E2LogH3 = N3.frac (581296597686356161440626104353883214927169806791) (3996088616372110158865105554296063219391247840637) := rfl
  have hInt19 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3996088616372110158865105554296063219391247840637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910347708032799284329683299479073593121375721910786381789185167116140533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5250695138710229835225 : Int) * (581296597686356161440626104353883214927169806791 : Int) * (910347708032799284329683299479073593121375721910786381789185167116140533 : Int) = (3052211219620546532604272414577454604753991659444520154410767016012975 : Int) * 227809689780920760360409 * 3996088616372110158865105554296063219391247840637 := rfl
  have hBridge23 : ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH3) = N3.frac (3052211219620546532604272414577454604753991659444520154410767016012975) (910347708032799284329683299479073593121375721910786381789185167116140533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (910347708032799284329683299479073593121375721910786381789185167116140533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4551738540163996421648416497395367965606878609553931908945925835580702665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 910347708032799284329683299479073593121375721910786381789185167116140533 + (3052211219620546532604272414577454604753991659444520154410767016012975 : Int) * 5) * (4551738540163996421648416497395367965606878609553931908945925835580702665 : Int) = (925608764130902016992704661551960866145145680208008982561239002196205408 : Int) * 5 * 910347708032799284329683299479073593121375721910786381789185167116140533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH3)) = N3.frac (925608764130902016992704661551960866145145680208008982561239002196205408) (4551738540163996421648416497395367965606878609553931908945925835580702665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4551738540163996421648416497395367965606878609553931908945925835580702665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4551738540163996421648416497395367965606878609553931908945925835580702665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (925608764130902016992704661551960866145145680208008982561239002196205408 : Int) * 4551738540163996421648416497395367965606878609553931908945925835580702665 = (925608764130902016992704661551960866145145680208008982561239002196205408 : Int) * 4551738540163996421648416497395367965606878609553931908945925835580702665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH3)) = q11EdgeS004G026082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 2 3 q11EdgeS004G026082E2LogH3 q11EdgeS004G026082E2LogH2 q11EdgeS004G026082E2LogH3_exact hBridge32
theorem q11EdgeS004G026082E2LogH1_exact : hsum (q11EdgeS004G026082E2LogY ^ 2) 1 5 = q11EdgeS004G026082E2LogH1 := by
  have hBridge1 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt2 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge6 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge8 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogH1 = N3.frac (210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077) (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E2LogH2 = N3.frac (925608764130902016992704661551960866145145680208008982561239002196205408) (4551738540163996421648416497395367965606878609553931908945925835580702665) := rfl
  have hInt19 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4551738540163996421648416497395367965606878609553931908945925835580702665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207386028959724231111896955073407147311575725178875667004231392506746251262346147192326173357997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5250695138710229835225 : Int) * (925608764130902016992704661551960866145145680208008982561239002196205408 : Int) * (207386028959724231111896955073407147311575725178875667004231392506746251262346147192326173357997 : Int) = (972017887633942195241898835548033047207144756821562138156475835899475146567312136808818779360 : Int) * 227809689780920760360409 * 4551738540163996421648416497395367965606878609553931908945925835580702665 := rfl
  have hBridge23 : ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH2) = N3.frac (972017887633942195241898835548033047207144756821562138156475835899475146567312136808818779360) (207386028959724231111896955073407147311575725178875667004231392506746251262346147192326173357997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207386028959724231111896955073407147311575725178875667004231392506746251262346147192326173357997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207386028959724231111896955073407147311575725178875667004231392506746251262346147192326173357997 + (972017887633942195241898835548033047207144756821562138156475835899475146567312136808818779360 : Int) * 3) * (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 : Int) = (210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077 : Int) * 3 * 207386028959724231111896955073407147311575725178875667004231392506746251262346147192326173357997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH2)) = N3.frac (210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077) (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077 : Int) * 622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 = (210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077 : Int) * 622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH2)) = q11EdgeS004G026082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 1 4 q11EdgeS004G026082E2LogH2 q11EdgeS004G026082E2LogH1 q11EdgeS004G026082E2LogH2_exact hBridge32
theorem q11EdgeS004G026082E2LogH0_exact : hsum (q11EdgeS004G026082E2LogY ^ 2) 0 6 = q11EdgeS004G026082E2LogH0 := by
  have hBridge1 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt2 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge6 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge8 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E2LogH0 = N3.frac (47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548) (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E2LogH1 = N3.frac (210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077) (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991) := rfl
  have hInt19 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5250695138710229835225 : Int) * (210302082622626057697622651580051246453197159449340353418700820014444676702048083602752629696077 : Int) * (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) = (368077374295753247811185590541805658749523150780524078410972374956654967520619057356388254333038648706368736512970775 : Int) * 227809689780920760360409 * 622158086879172693335690865220221441934727175536627001012694177520238753787038441576978520073991 := rfl
  have hBridge23 : ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH1) = N3.frac (368077374295753247811185590541805658749523150780524078410972374956654967520619057356388254333038648706368736512970775) (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 + (368077374295753247811185590541805658749523150780524078410972374956654967520619057356388254333038648706368736512970775 : Int) * 1) * (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) = (47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548 : Int) * 1 * 47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH1)) = N3.frac (47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548) (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548 : Int) * 47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 = (47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548 : Int) * 47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082E2LogY ^ 2) * q11EdgeS004G026082E2LogH1)) = q11EdgeS004G026082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 0 5 q11EdgeS004G026082E2LogH1 q11EdgeS004G026082E2LogH0 q11EdgeS004G026082E2LogH1_exact hBridge32
theorem q11EdgeS004G026082E2LogP0_exact : (q11EdgeS004G026082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082E2LogP0 := by
  have hBridge1 : q11EdgeS004G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082E2LogP1_exact : (q11EdgeS004G026082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082E2LogP1 := by
  have hBridge1 : q11EdgeS004G026082E2LogP1 = N3.frac (5250695138710229835225) (227809689780920760360409) := rfl
  have hBridge2 : q11EdgeS004G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt4 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge8 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge10 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5250695138710229835225 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 1 * 227809689780920760360409 := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogP0 * (q11EdgeS004G026082E2LogY ^ 2)) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5250695138710229835225 : Int) * 227809689780920760360409 = (5250695138710229835225 : Int) * 227809689780920760360409 := rfl
  have hBridge19 : (q11EdgeS004G026082E2LogP0 * (q11EdgeS004G026082E2LogY ^ 2)) = q11EdgeS004G026082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 0 q11EdgeS004G026082E2LogP0 q11EdgeS004G026082E2LogP1 q11EdgeS004G026082E2LogP0_exact hBridge19
theorem q11EdgeS004G026082E2LogP2_exact : (q11EdgeS004G026082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082E2LogP2 := by
  have hBridge1 : q11EdgeS004G026082E2LogP2 = N3.frac (27569799439675239729861323690943730650800625) (51897254758079352712533838367481340511574647281) := rfl
  have hBridge2 : q11EdgeS004G026082E2LogP1 = N3.frac (5250695138710229835225) (227809689780920760360409) := rfl
  have hBridge3 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt4 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge8 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge10 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge9.trans hBridge8
  have hInt11 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51897254758079352712533838367481340511574647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5250695138710229835225 : Int) * (5250695138710229835225 : Int) * (51897254758079352712533838367481340511574647281 : Int) = (27569799439675239729861323690943730650800625 : Int) * 227809689780920760360409 * 227809689780920760360409 := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogP1 * (q11EdgeS004G026082E2LogY ^ 2)) = N3.frac (27569799439675239729861323690943730650800625) (51897254758079352712533838367481340511574647281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51897254758079352712533838367481340511574647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51897254758079352712533838367481340511574647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27569799439675239729861323690943730650800625 : Int) * 51897254758079352712533838367481340511574647281 = (27569799439675239729861323690943730650800625 : Int) * 51897254758079352712533838367481340511574647281 := rfl
  have hBridge19 : (q11EdgeS004G026082E2LogP1 * (q11EdgeS004G026082E2LogY ^ 2)) = q11EdgeS004G026082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 1 q11EdgeS004G026082E2LogP1 q11EdgeS004G026082E2LogP2 q11EdgeS004G026082E2LogP1_exact hBridge19
theorem q11EdgeS004G026082E2LogP3_exact : (q11EdgeS004G026082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082E2LogP3 := by
  have hBridge1 : q11EdgeS004G026082E2LogP3 = N3.frac (144760611893118799661794128559134242596859772139726159908077015625) (11822697506919471225060822071156799910667217167672550412846560611897929) := rfl
  have hBridge2 : q11EdgeS004G026082E2LogP2 = N3.frac (27569799439675239729861323690943730650800625) (51897254758079352712533838367481340511574647281) := rfl
  have hBridge3 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt4 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge8 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge10 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge9.trans hBridge8
  have hInt11 : (51897254758079352712533838367481340511574647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11822697506919471225060822071156799910667217167672550412846560611897929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27569799439675239729861323690943730650800625 : Int) * (5250695138710229835225 : Int) * (11822697506919471225060822071156799910667217167672550412846560611897929 : Int) = (144760611893118799661794128559134242596859772139726159908077015625 : Int) * 51897254758079352712533838367481340511574647281 * 227809689780920760360409 := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogP2 * (q11EdgeS004G026082E2LogY ^ 2)) = N3.frac (144760611893118799661794128559134242596859772139726159908077015625) (11822697506919471225060822071156799910667217167672550412846560611897929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11822697506919471225060822071156799910667217167672550412846560611897929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11822697506919471225060822071156799910667217167672550412846560611897929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144760611893118799661794128559134242596859772139726159908077015625 : Int) * 11822697506919471225060822071156799910667217167672550412846560611897929 = (144760611893118799661794128559134242596859772139726159908077015625 : Int) * 11822697506919471225060822071156799910667217167672550412846560611897929 := rfl
  have hBridge19 : (q11EdgeS004G026082E2LogP2 * (q11EdgeS004G026082E2LogY ^ 2)) = q11EdgeS004G026082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 2 q11EdgeS004G026082E2LogP2 q11EdgeS004G026082E2LogP3 q11EdgeS004G026082E2LogP2_exact hBridge19
theorem q11EdgeS004G026082E2LogP4_exact : (q11EdgeS004G026082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082E2LogP4 := by
  have hBridge1 : q11EdgeS004G026082E2LogP4 = N3.frac (760093841143917162572498415577538942747070479430070896549979269099873071203953500390625) (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961) := rfl
  have hBridge2 : q11EdgeS004G026082E2LogP3 = N3.frac (144760611893118799661794128559134242596859772139726159908077015625) (11822697506919471225060822071156799910667217167672550412846560611897929) := rfl
  have hBridge3 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt4 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge8 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge10 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge9.trans hBridge8
  have hInt11 : (11822697506919471225060822071156799910667217167672550412846560611897929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144760611893118799661794128559134242596859772139726159908077015625 : Int) * (5250695138710229835225 : Int) * (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 : Int) = (760093841143917162572498415577538942747070479430070896549979269099873071203953500390625 : Int) * 11822697506919471225060822071156799910667217167672550412846560611897929 * 227809689780920760360409 := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogP3 * (q11EdgeS004G026082E2LogY ^ 2)) = N3.frac (760093841143917162572498415577538942747070479430070896549979269099873071203953500390625) (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (760093841143917162572498415577538942747070479430070896549979269099873071203953500390625 : Int) * 2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 = (760093841143917162572498415577538942747070479430070896549979269099873071203953500390625 : Int) * 2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 := rfl
  have hBridge19 : (q11EdgeS004G026082E2LogP3 * (q11EdgeS004G026082E2LogY ^ 2)) = q11EdgeS004G026082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 3 q11EdgeS004G026082E2LogP3 q11EdgeS004G026082E2LogP4 q11EdgeS004G026082E2LogP3_exact hBridge19
theorem q11EdgeS004G026082E2LogP5_exact : (q11EdgeS004G026082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082E2LogP5 := by
  have hBridge1 : q11EdgeS004G026082E2LogP5 = N3.frac (3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625) (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049) := rfl
  have hBridge2 : q11EdgeS004G026082E2LogP4 = N3.frac (760093841143917162572498415577538942747070479430070896549979269099873071203953500390625) (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961) := rfl
  have hBridge3 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt4 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge8 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge10 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge9.trans hBridge8
  have hInt11 : (2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (760093841143917162572498415577538942747070479430070896549979269099873071203953500390625 : Int) * (5250695138710229835225 : Int) * (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 : Int) = (3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625 : Int) * 2693325051424990014440220195758534380669814612712671000054953149438263003407092820679560692961 * 227809689780920760360409 := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogP4 * (q11EdgeS004G026082E2LogY ^ 2)) = N3.frac (3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625) (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625 : Int) * 613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 = (3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625 : Int) * 613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 := rfl
  have hBridge19 : (q11EdgeS004G026082E2LogP4 * (q11EdgeS004G026082E2LogY ^ 2)) = q11EdgeS004G026082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 4 q11EdgeS004G026082E2LogP4 q11EdgeS004G026082E2LogP5 q11EdgeS004G026082E2LogP4_exact hBridge19
theorem q11EdgeS004G026082E2LogP6_exact : (q11EdgeS004G026082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082E2LogP6 := by
  have hBridge1 : q11EdgeS004G026082E2LogP6 = N3.frac (20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625) (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041) := rfl
  have hBridge2 : q11EdgeS004G026082E2LogP5 = N3.frac (3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625) (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049) := rfl
  have hBridge3 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hInt4 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge8 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge10 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge9.trans hBridge8
  have hInt11 : (613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3991021036657951527345354615070602275499912386605074842967358127030256968657695236308734375232245566884765625 : Int) * (5250695138710229835225 : Int) * (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 : Int) = (20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625 : Int) * 613565544444309429074272945415367792309686844181667580903349773629136317188903283209587935830643068350530560149381049 * 227809689780920760360409 := rfl
  have hBridge15 : (q11EdgeS004G026082E2LogP5 * (q11EdgeS004G026082E2LogY ^ 2)) = N3.frac (20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625) (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625 : Int) * 139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 = (20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625 : Int) * 139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 := rfl
  have hBridge19 : (q11EdgeS004G026082E2LogP5 * (q11EdgeS004G026082E2LogY ^ 2)) = q11EdgeS004G026082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2LogY ^ 2) 5 q11EdgeS004G026082E2LogP5 q11EdgeS004G026082E2LogP6 q11EdgeS004G026082E2LogP5_exact hBridge19
def q11EdgeS004G026082E2LogPositive : QI := ⟨((-168225784783 : Rat) / 549755813888), ((-336451569461 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082E2LogPositive_exact : logPos q11EdgeS004G026082E2LogArgument q11EdgeS004G026082E2LogK = q11EdgeS004G026082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082E2LogArgument q11EdgeS004G026082E2LogK q11EdgeS004G026082E2LogDown q11EdgeS004G026082E2LogUp q11EdgeS004G026082E2LogY q11EdgeS004G026082E2LogH0 q11EdgeS004G026082E2LogP6 q11EdgeS004G026082E2LogPositive
    q11EdgeS004G026082E2LogDown_exact q11EdgeS004G026082E2LogUp_exact q11EdgeS004G026082E2LogY_exact q11EdgeS004G026082E2LogH0_exact q11EdgeS004G026082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E2LogDown = N3.frac (202416226459) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G026082E2LogUp = N3.frac (809664905837) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082E2LogY = N3.frac (-72461680485) (477294133403) := rfl
  have hBridge7 : q11EdgeS004G026082E2LogH0 = N3.frac (47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548) (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773) := rfl
  have hBridge8 : q11EdgeS004G026082E2LogP6 = N3.frac (20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625) (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (202416226459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202416226458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (477294133403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477294133402 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-72461680485 : Int) * 1 < (0 : Int) * 477294133403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72461680484 rfl
  have hBridge16 : q11EdgeS004G026082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082E2LogY) = N3.frac (72461680485) (477294133403) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-72461680485) (477294133403))
  have hInt18 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-72461680485 : Int) * (47612624296507579286530202387525125666595410152768927807968904944400151391066171864494659313292554911697221868015311548 : Int) * (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 : Int) = (-3450090768825880111641355789707229805962309248257467084857074226896460460085065229137108719148734627340721480062280346478906740780 : Int) * 477294133403 * 47244546922211826038719016796983320007845887001988403729557932569443496423545552807138271058959516262990853131502340773 := rfl
  have hBridge22 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0) = N3.frac (-3450090768825880111641355789707229805962309248257467084857074226896460460085065229137108719148734627340721480062280346478906740780) (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3450090768825880111641355789707229805962309248257467084857074226896460460085065229137108719148734627340721480062280346478906740780 : Int) * (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 : Int) = (-6900181537651760223282711579414459611924618496514934169714148453792920920170130458274217438297469254681442960124560692957813481560 : Int) * 1 * 22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) = N3.frac (-6900181537651760223282711579414459611924618496514934169714148453792920920170130458274217438297469254681442960124560692957813481560) (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66714348956642430475446747184291277595169008683366582089877528532991307073764867607933942532011186732325253599785561366227957897436301680340634435536523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72461680485 : Int) * (20955634755670168066917013122189601184629913643643055632935279613172056156835842789011195528077239271413383763532335056406494140625 : Int) * (66714348956642430475446747184291277595169008683366582089877528532991307073764867607933942532011186732325253599785561366227957897436301680340634435536523 : Int) = (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125 : Int) * 477294133403 * 139776176340119880355576118931665354591123521694627247485865802159749968691497890725717955911992847604921504482440799371410491967555514489041 := rfl
  have hBridge32 : ((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) = N3.frac (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125) (66714348956642430475446747184291277595169008683366582089877528532991307073764867607933942532011186732325253599785561366227957897436301680340634435536523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (477294133403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-72461680485 : Int) * (-72461680485 : Int) * (227809689780920760360409 : Int) = (5250695138710229835225 : Int) * 477294133403 * 477294133403 := rfl
  have hBridge37 : (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) = N3.frac (5250695138710229835225) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082E2LogY ^ 2) = (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogY) := pow_two q11EdgeS004G026082E2LogY
  have hBridge39 : (q11EdgeS004G026082E2LogY ^ 2) = N3.frac (5250695138710229835225) (227809689780920760360409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 227809689780920760360409 - (5250695138710229835225 : Int) * 1) * (227809689780920760360409 : Int) = (222558994642210530525184 : Int) * 1 * 227809689780920760360409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2)) = N3.frac (222558994642210530525184) (227809689780920760360409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (66714348956642430475446747184291277595169008683366582089877528532991307073764867607933942532011186732325253599785561366227957897436301680340634435536523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227809689780920760360409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (65176676401599963064416419773164540308688756023956729584074813053075997732045780938479842850746177868792174698081173036206199475317089695716036415848448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (222558994642210530525184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125 : Int) * 227809689780920760360409 * (65176676401599963064416419773164540308688756023956729584074813053075997732045780938479842850746177868792174698081173036206199475317089695716036415848448 : Int) = (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125 : Int) * 66714348956642430475446747184291277595169008683366582089877528532991307073764867607933942532011186732325253599785561366227957897436301680340634435536523 * (222558994642210530525184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))) = N3.frac (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125) (65176676401599963064416419773164540308688756023956729584074813053075997732045780938479842850746177868792174698081173036206199475317089695716036415848448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65176676401599963064416419773164540308688756023956729584074813053075997732045780938479842850746177868792174698081173036206199475317089695716036415848448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125 : Int) * (32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 : Int) = (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125 : Int) * 1 * 65176676401599963064416419773164540308688756023956729584074813053075997732045780938479842850746177868792174698081173036206199475317089695716036415848448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2)))) = N3.frac (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125) (32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G026082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G026082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G026082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((809664905837 : Int) * 274877906944 - (202416226459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G026082E2LogUp - q11EdgeS004G026082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (809664905836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (202416226459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (809664905836 : Int) = (1 : Int) * 1099511627776 * (202416226459 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082E2LogUp - q11EdgeS004G026082E2LogDown) / q11EdgeS004G026082E2LogDown) = N3.frac (1) (809664905836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6900181537651760223282711579414459611924618496514934169714148453792920920170130458274217438297469254681442960124560692957813481560 : Int) * 32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 - (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125 : Int) * 22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519) * (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) = (-767848733051182061091197670461383596518529591926059420902990011128908536054466280448466604195922425522330506651524362340991938606040019585743063581444145 : Int) * 22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 * 32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) = N3.frac (-767848733051182061091197670461383596518529591926059420902990011128908536054466280448466604195922425522330506651524362340991938606040019585743063581444145) (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-767848733051182061091197670461383596518529591926059420902990011128908536054466280448466604195922425522330506651524362340991938606040019585743063581444145 : Int) * 1 + (0 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) * (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) = (-767848733051182061091197670461383596518529591926059420902990011128908536054466280448466604195922425522330506651524362340991938606040019585743063581444145 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) + ((q11EdgeS004G026082E2LogK : Rat) * L2.lo)) = N3.frac (-767848733051182061091197670461383596518529591926059420902990011128908536054466280448466604195922425522330506651524362340991938606040019585743063581444145) (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6900181537651760223282711579414459611924618496514934169714148453792920920170130458274217438297469254681442960124560692957813481560 : Int) * 32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 + (1518480510025732760511190703870655144630230295418805248662835674013807930567115888773020519443393758486050808625766857823291830696993408203125 : Int) * 22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519) * (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) = (-767848732817336062547234825342660228122448699653003955408494002834831842256339859141130757324877265528047867844672537812623842501253077658406078718162895 : Int) * 22549545081254464361148583446332354507790633797391916895954646602016842743450504471777635077481797433604304286316058538715028140519 * 32588338200799981532208209886582270154344378011978364792037406526537998866022890469239921425373088934396087349040586518103099737658544847858018207924224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) = N3.frac (-767848732817336062547234825342660228122448699653003955408494002834831842256339859141130757324877265528047867844672537812623842501253077658406078718162895) (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (809664905836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-767848732817336062547234825342660228122448699653003955408494002834831842256339859141130757324877265528047867844672537812623842501253077658406078718162895 : Int) * 809664905836 + (1 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) * (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) = (-767848732814236876669997526555936045757689517772759509028496864493619840916983063389953322608045691203503651972268466826557919565464194595134117199230927 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 * 809664905836 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) + ((q11EdgeS004G026082E2LogUp - q11EdgeS004G026082E2LogDown) / q11EdgeS004G026082E2LogDown)) = N3.frac (-767848732814236876669997526555936045757689517772759509028496864493619840916983063389953322608045691203503651972268466826557919565464194595134117199230927) (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-767848732814236876669997526555936045757689517772759509028496864493619840916983063389953322608045691203503651972268466826557919565464194595134117199230927 : Int) * 1 + (0 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) * (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Int) = (-767848732814236876669997526555936045757689517772759509028496864493619840916983063389953322608045691203503651972268466826557919565464194595134117199230927 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) + ((q11EdgeS004G026082E2LogUp - q11EdgeS004G026082E2LogDown) / q11EdgeS004G026082E2LogDown)) + ((q11EdgeS004G026082E2LogK : Rat) * L2.hi)) = N3.frac (-767848732814236876669997526555936045757689517772759509028496864493619840916983063389953322608045691203503651972268466826557919565464194595134117199230927) (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-336451569566 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 ≤ (-767848733051182061091197670461383596518529591926059420902990011128908536054466280448466604195922425522330506651524362340991938606040019585743063581444145 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2078371165502041031010688877644757133350126989516125650690010349820578166612643845049375893996047048893142376217041653148721071055056195487284958853070848 rfl
  have hInt115 : (-767848733051182061091197670461383596518529591926059420902990011128908536054466280448466604195922425522330506651524362340991938606040019585743063581444145 : Int) * 1099511627776 < ((-336451569566 : Int)+1) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430930875959557546969343283622077668534390117406208438296869952722847746071118721082098055757680799055356349659083508745217608744651757797782443157094399 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) + ((q11EdgeS004G026082E2LogK : Rat) * L2.lo))) = N3.frac (-336451569566) 1099511627776 := root129_rdn_cert (-336451569566 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-336451569461 : Int)-1) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 < (-767848732814236876669997526555936045757689517772759509028496864493619840916983063389953322608045691203503651972268466826557919565464194595134117199230927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1634944270134075550051426476737594946867678936634691467976989479609471347388405844577883258140748413340126942619949994832401499663971604015836726479028223 rfl
  have hInt119 : (-767848732814236876669997526555936045757689517772759509028496864493619840916983063389953322608045691203503651972268466826557919565464194595134117199230927 : Int) * 1099511627776 ≤ (-336451569461 : Int) * 2509302041461598577980032161266834801884517106922334088986880302543425912683762566131473949753727847948498725876125161893938679799707953285067402010165248 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 874357771327523027928605684529239855016838170287642621009890822933954565295356721553590691612979434608371783256175167061537180135736349269230675531137024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) + ((q11EdgeS004G026082E2LogUp - q11EdgeS004G026082E2LogDown) / q11EdgeS004G026082E2LogDown)) + ((q11EdgeS004G026082E2LogK : Rat) * L2.hi))) = N3.frac (-336451569461) 1099511627776 := root129_rup_cert (-336451569461 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082E2LogPositive.lo = N3.frac (-168225784783) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G026082E2LogPositive.hi = N3.frac (-336451569461) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-336451569566 : Int) * 549755813888 = (-168225784783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) + ((q11EdgeS004G026082E2LogK : Rat) * L2.lo))) = q11EdgeS004G026082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-336451569461 : Int) * 1099511627776 = (-336451569461 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082E2LogY * q11EdgeS004G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082E2LogY) * q11EdgeS004G026082E2LogP6) / ((1 : Rat) - (q11EdgeS004G026082E2LogY ^ 2))))) + ((q11EdgeS004G026082E2LogUp - q11EdgeS004G026082E2LogDown) / q11EdgeS004G026082E2LogDown)) + ((q11EdgeS004G026082E2LogK : Rat) * L2.hi))) = q11EdgeS004G026082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082E2LogValue : QI := ⟨((-168225784783 : Rat) / 549755813888), ((-336451569461 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082E2LogValue_exact : logI q11EdgeS004G026082E2LogArgument = q11EdgeS004G026082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082E2LogArgument q11EdgeS004G026082E2LogK q11EdgeS004G026082E2LogPositive q11EdgeS004G026082E2LogValue q11EdgeS004G026082E2LogK_exact q11EdgeS004G026082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E2LogArgument = N3.frac (26645641794709398550992433382639950669426961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (26645641794709398550992433382639950669426961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26645641794709398550992433382639950669426960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082E2LogPositive.lo = N3.frac (-168225784783) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G026082E2LogPositive.hi = N3.frac (-336451569461) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G026082E2LogValue.lo = N3.frac (-168225784783) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G026082E2LogValue.hi = N3.frac (-336451569461) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-168225784783 : Int) * 549755813888 = (-168225784783 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G026082E2LogPositive.lo = q11EdgeS004G026082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-336451569461 : Int) * 1099511627776 = (-336451569461 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G026082E2LogPositive.hi = q11EdgeS004G026082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082E2AtanMagnitude : Rat := ((151189085459758445719 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082E2AtanReduced : Rat := ((151189085459758445719 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082E2AtanRatio : Rat := ((151189085459758445719 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082E2AtanDown : Rat := ((32217625955 : Rat) / 1099511627776)
def q11EdgeS004G026082E2AtanUp : Rat := ((8054406489 : Rat) / 274877906944)
def q11EdgeS004G026082E2AtanIndex : Nat := 0
theorem q11EdgeS004G026082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082E2AtanArgument = q11EdgeS004G026082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082E2AtanArgument = N3.frac (-151189085459758445719) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-151189085459758445719 : Int) * 1 < (0 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151189085459758445718 rfl
  have hBridge6 : q11EdgeS004G026082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G026082E2AtanArgument) = N3.frac (151189085459758445719) (5159727091150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-151189085459758445719) (5159727091150000000000))
  have hBridge8 : q11EdgeS004G026082E2AtanMagnitude = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (151189085459758445719 : Int) * 5159727091150000000000 = (151189085459758445719 : Int) * 5159727091150000000000 := rfl
  have hBridge12 : (-q11EdgeS004G026082E2AtanArgument) = q11EdgeS004G026082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G026082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082E2AtanMagnitude = q11EdgeS004G026082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G026082E2AtanMagnitude = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (151189085459758445719 : Int) * 1 ≤ (1 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5008538005690241554281 rfl
  have hBridge6 : q11EdgeS004G026082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082E2AtanReduced = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (151189085459758445719 : Int) * 5159727091150000000000 = (151189085459758445719 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082E2AtanMagnitude = q11EdgeS004G026082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082E2AtanIndex_exact : atIdx q11EdgeS004G026082E2AtanReduced = q11EdgeS004G026082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G026082E2AtanReduced = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (151189085459758445719 : Int) * 8 < (1 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3950214407471932434247 rfl
  have hBridge13 : q11EdgeS004G026082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G026082E2AtanIndex]
theorem q11EdgeS004G026082E2AtanRatio_exact : (q11EdgeS004G026082E2AtanReduced - (q11EdgeS004G026082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082E2AtanReduced * ((q11EdgeS004G026082E2AtanIndex : Rat) / 4)) = q11EdgeS004G026082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G026082E2AtanReduced = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G026082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G026082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G026082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((151189085459758445719 : Int) * 1 - (0 : Int) * 5159727091150000000000) * (5159727091150000000000 : Int) = (151189085459758445719 : Int) * 5159727091150000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G026082E2AtanReduced - ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (151189085459758445719) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151189085459758445719 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5159727091150000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G026082E2AtanReduced * ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082E2AtanReduced * ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (151189085459758445719 : Int) * 1 * (5159727091150000000000 : Int) = (151189085459758445719 : Int) * 5159727091150000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082E2AtanReduced - ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082E2AtanReduced * ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (151189085459758445719) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082E2AtanRatio = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hInt35 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (151189085459758445719 : Int) * 5159727091150000000000 = (151189085459758445719 : Int) * 5159727091150000000000 := rfl
  have hBridge38 : ((q11EdgeS004G026082E2AtanReduced - ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082E2AtanReduced * ((q11EdgeS004G026082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082E2AtanDown_exact : rdn q11EdgeS004G026082E2AtanRatio = q11EdgeS004G026082E2AtanDown := by
  have hBridge1 : q11EdgeS004G026082E2AtanRatio = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hInt2 : 0 < (5159727091150000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32217625955 : Int) * 5159727091150000000000 ≤ (151189085459758445719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3272891198011428690944 rfl
  have hInt4 : (151189085459758445719 : Int) * 1099511627776 < ((32217625955 : Int)+1) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1886835893138571309055 rfl
  have hBridge5 : (rdn q11EdgeS004G026082E2AtanRatio) = N3.frac (32217625955) 1099511627776 := root129_rdn_cert (32217625955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32217625955 : Int) * 1099511627776 = (32217625955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082E2AtanRatio) = q11EdgeS004G026082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082E2AtanUp_exact : rup q11EdgeS004G026082E2AtanRatio = q11EdgeS004G026082E2AtanUp := by
  have hBridge1 : q11EdgeS004G026082E2AtanRatio = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hInt2 : 0 < (5159727091150000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32217625956 : Int)-1) * 5159727091150000000000 < (151189085459758445719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3272891198011428690943 rfl
  have hInt4 : (151189085459758445719 : Int) * 1099511627776 ≤ (32217625956 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1886835893138571309056 rfl
  have hBridge5 : (rup q11EdgeS004G026082E2AtanRatio) = N3.frac (32217625956) 1099511627776 := root129_rup_cert (32217625956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082E2AtanUp = N3.frac (8054406489) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32217625956 : Int) * 274877906944 = (8054406489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082E2AtanRatio) = q11EdgeS004G026082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082E2AtanH0 : Rat := ((1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G026082E2AtanH1 : Rat := ((493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G026082E2AtanH2 : Rat := ((1223674600621490967809240149862240997465459428916162479554822976717926664893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G026082E2AtanH3 : Rat := ((144592107654341380548736512394412101779606676281199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G026082E2AtanH4 : Rat := ((13288842236961334314809711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G026082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082E2AtanP1 : Rat := ((1037975422176289662025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082E2AtanP2 : Rat := ((1077392977042046756700351544036888727100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082E2AtanP3 : Rat := ((1118307430194988037820629728422993537976264088671851639416265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082E2AtanP4 : Rat := ((1160775626979524289750940823701918844480542810471205223608595502417104385318875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082E2AtanP5 : Rat := ((1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082E2AtanP6 : Rat := ((1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082E2AtanH6_exact : hsum (-q11EdgeS004G026082E2AtanDown ^ 2) 6 0 = q11EdgeS004G026082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge8 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (-1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082E2AtanH5_exact : hsum (-q11EdgeS004G026082E2AtanDown ^ 2) 5 1 = q11EdgeS004G026082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge8 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (-1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1037975422176289662025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH6)) = q11EdgeS004G026082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E2AtanDown ^ 2) 5 0 q11EdgeS004G026082E2AtanH6 q11EdgeS004G026082E2AtanH5 q11EdgeS004G026082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1fce1c4a9ed882da : q11EdgeS004G026082E2AtanH4 = N3.frac (13288842236961334314809711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanH4_exact : hsum (-q11EdgeS004G026082E2AtanDown ^ 2) 4 2 = q11EdgeS004G026082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge8 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (-1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E2AtanH4 = N3.frac (13288842236961334314809711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fce1c4a9ed882da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1037975422176289662025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1037975422176289662025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH5) = N3.frac (-1037975422176289662025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1037975422176289662025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288842236961334314809711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH5)) = N3.frac (13288842236961334314809711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288842236961334314809711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288842236961334314809711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH5)) = q11EdgeS004G026082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E2AtanDown ^ 2) 4 1 q11EdgeS004G026082E2AtanH5 q11EdgeS004G026082E2AtanH4 q11EdgeS004G026082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_650866591a1955cb : q11EdgeS004G026082E2AtanH3 = N3.frac (144592107654341380548736512394412101779606676281199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanH3_exact : hsum (-q11EdgeS004G026082E2AtanDown ^ 2) 3 3 = q11EdgeS004G026082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge8 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (-1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E2AtanH3 = N3.frac (144592107654341380548736512394412101779606676281199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_650866591a1955cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E2AtanH4 = N3.frac (13288842236961334314809711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fce1c4a9ed882da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1037975422176289662025 : Int) * (13288842236961334314809711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13793491631144050489755149214273880904377924775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH4) = N3.frac (-13793491631144050489755149214273880904377924775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13793491631144050489755149214273880904377924775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144592107654341380548736512394412101779606676281199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH4)) = N3.frac (144592107654341380548736512394412101779606676281199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144592107654341380548736512394412101779606676281199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144592107654341380548736512394412101779606676281199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH4)) = q11EdgeS004G026082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E2AtanDown ^ 2) 3 2 q11EdgeS004G026082E2AtanH4 q11EdgeS004G026082E2AtanH3 q11EdgeS004G026082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c8095c8a19d06959 : q11EdgeS004G026082E2AtanH2 = N3.frac (1223674600621490967809240149862240997465459428916162479554822976717926664893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanH2_exact : hsum (-q11EdgeS004G026082E2AtanDown ^ 2) 2 4 = q11EdgeS004G026082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge8 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (-1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E2AtanH2 = N3.frac (1223674600621490967809240149862240997465459428916162479554822976717926664893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c8095c8a19d06959
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E2AtanH3 = N3.frac (144592107654341380548736512394412101779606676281199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_650866591a1955cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1037975422176289662025 : Int) * (144592107654341380548736512394412101779606676281199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-150083053985874518397003630520306800597382323728291684690024155571767975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH3) = N3.frac (-150083053985874518397003630520306800597382323728291684690024155571767975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-150083053985874518397003630520306800597382323728291684690024155571767975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223674600621490967809240149862240997465459428916162479554822976717926664893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH3)) = N3.frac (1223674600621490967809240149862240997465459428916162479554822976717926664893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223674600621490967809240149862240997465459428916162479554822976717926664893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223674600621490967809240149862240997465459428916162479554822976717926664893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH3)) = q11EdgeS004G026082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E2AtanDown ^ 2) 2 3 q11EdgeS004G026082E2AtanH3 q11EdgeS004G026082E2AtanH2 q11EdgeS004G026082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f6297e18dfa76c2 : q11EdgeS004G026082E2AtanH1 = N3.frac (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanH1_exact : hsum (-q11EdgeS004G026082E2AtanDown ^ 2) 1 5 = q11EdgeS004G026082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge8 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (-1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E2AtanH1 = N3.frac (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f6297e18dfa76c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E2AtanH2 = N3.frac (1223674600621490967809240149862240997465459428916162479554822976717926664893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c8095c8a19d06959
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1037975422176289662025 : Int) * (1223674600621490967809240149862240997465459428916162479554822976717926664893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-254028832037298946270624791543856788380237199381083495334292709394958363996334399071744480557665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH2) = N3.frac (-254028832037298946270624791543856788380237199381083495334292709394958363996334399071744480557665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-254028832037298946270624791543856788380237199381083495334292709394958363996334399071744480557665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH2)) = N3.frac (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH2)) = q11EdgeS004G026082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E2AtanDown ^ 2) 1 4 q11EdgeS004G026082E2AtanH2 q11EdgeS004G026082E2AtanH1 q11EdgeS004G026082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_97fbb81351cdf7b8 : q11EdgeS004G026082E2AtanH0 = N3.frac (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanH0_exact : hsum (-q11EdgeS004G026082E2AtanDown ^ 2) 0 6 = q11EdgeS004G026082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge8 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (-1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E2AtanH0 = N3.frac (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97fbb81351cdf7b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E2AtanH1 = N3.frac (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f6297e18dfa76c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1037975422176289662025 : Int) * (493158976465692930086979389333622681684844507465005706362432318697537798291331632656232497601791391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-511886896797004516915180864001334852209363381163466844079637216435844872162521857008743383636492087041233429353944626775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH1) = N3.frac (-511886896797004516915180864001334852209363381163466844079637216435844872162521857008743383636492087041233429353944626775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-511886896797004516915180864001334852209363381163466844079637216435844872162521857008743383636492087041233429353944626775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH1)) = N3.frac (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082E2AtanDown ^ 2)) * q11EdgeS004G026082E2AtanH1)) = q11EdgeS004G026082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E2AtanDown ^ 2) 0 5 q11EdgeS004G026082E2AtanH1 q11EdgeS004G026082E2AtanH0 q11EdgeS004G026082E2AtanH1_exact hBridge33
theorem q11EdgeS004G026082E2AtanP0_exact : (q11EdgeS004G026082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87ff5b4626726182 : q11EdgeS004G026082E2AtanP1 = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanP1_exact : (q11EdgeS004G026082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G026082E2AtanP1 = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87ff5b4626726182
  have hBridge2 : q11EdgeS004G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge10 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1037975422176289662025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2AtanP0 * (q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1037975422176289662025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1037975422176289662025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E2AtanP0 * (q11EdgeS004G026082E2AtanDown ^ 2)) = q11EdgeS004G026082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2AtanDown ^ 2) 0 q11EdgeS004G026082E2AtanP0 q11EdgeS004G026082E2AtanP1 q11EdgeS004G026082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3be6bbf442a78e90 : q11EdgeS004G026082E2AtanP2 = N3.frac (1077392977042046756700351544036888727100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanP2_exact : (q11EdgeS004G026082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G026082E2AtanP2 = N3.frac (1077392977042046756700351544036888727100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3be6bbf442a78e90
  have hBridge2 : q11EdgeS004G026082E2AtanP1 = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87ff5b4626726182
  have hBridge3 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge10 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1037975422176289662025 : Int) * (1037975422176289662025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1077392977042046756700351544036888727100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2AtanP1 * (q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (1077392977042046756700351544036888727100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1077392977042046756700351544036888727100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1077392977042046756700351544036888727100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E2AtanP1 * (q11EdgeS004G026082E2AtanDown ^ 2)) = q11EdgeS004G026082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2AtanDown ^ 2) 1 q11EdgeS004G026082E2AtanP1 q11EdgeS004G026082E2AtanP2 q11EdgeS004G026082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_270c076b672c62b7 : q11EdgeS004G026082E2AtanP3 = N3.frac (1118307430194988037820629728422993537976264088671851639416265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanP3_exact : (q11EdgeS004G026082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G026082E2AtanP3 = N3.frac (1118307430194988037820629728422993537976264088671851639416265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_270c076b672c62b7
  have hBridge2 : q11EdgeS004G026082E2AtanP2 = N3.frac (1077392977042046756700351544036888727100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3be6bbf442a78e90
  have hBridge3 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge10 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1077392977042046756700351544036888727100625 : Int) * (1037975422176289662025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1118307430194988037820629728422993537976264088671851639416265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2AtanP2 * (q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (1118307430194988037820629728422993537976264088671851639416265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1118307430194988037820629728422993537976264088671851639416265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1118307430194988037820629728422993537976264088671851639416265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E2AtanP2 * (q11EdgeS004G026082E2AtanDown ^ 2)) = q11EdgeS004G026082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2AtanDown ^ 2) 2 q11EdgeS004G026082E2AtanP2 q11EdgeS004G026082E2AtanP3 q11EdgeS004G026082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f66f5cfb040c4de7 : q11EdgeS004G026082E2AtanP4 = N3.frac (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanP4_exact : (q11EdgeS004G026082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G026082E2AtanP4 = N3.frac (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f66f5cfb040c4de7
  have hBridge2 : q11EdgeS004G026082E2AtanP3 = N3.frac (1118307430194988037820629728422993537976264088671851639416265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_270c076b672c62b7
  have hBridge3 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge10 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1118307430194988037820629728422993537976264088671851639416265625 : Int) * (1037975422176289662025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2AtanP3 * (q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E2AtanP3 * (q11EdgeS004G026082E2AtanDown ^ 2)) = q11EdgeS004G026082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2AtanDown ^ 2) 3 q11EdgeS004G026082E2AtanP3 q11EdgeS004G026082E2AtanP4 q11EdgeS004G026082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4479cb0e39993685 : q11EdgeS004G026082E2AtanP5 = N3.frac (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanP5_exact : (q11EdgeS004G026082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G026082E2AtanP5 = N3.frac (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4479cb0e39993685
  have hBridge2 : q11EdgeS004G026082E2AtanP4 = N3.frac (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f66f5cfb040c4de7
  have hBridge3 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge10 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1160775626979524289750940823701918844480542810471205223608595502417104385318875390625 : Int) * (1037975422176289662025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2AtanP4 * (q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E2AtanP4 * (q11EdgeS004G026082E2AtanDown ^ 2)) = q11EdgeS004G026082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2AtanDown ^ 2) 4 q11EdgeS004G026082E2AtanP4 q11EdgeS004G026082E2AtanP5 q11EdgeS004G026082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c363c79edf685d87 : q11EdgeS004G026082E2AtanP6 = N3.frac (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanP6_exact : (q11EdgeS004G026082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G026082E2AtanP6 = N3.frac (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c363c79edf685d87
  have hBridge2 : q11EdgeS004G026082E2AtanP5 = N3.frac (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4479cb0e39993685
  have hBridge3 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32217625955 : Int) * (32217625955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037975422176289662025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E2AtanDown ^ 2) = (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanDown) := pow_two q11EdgeS004G026082E2AtanDown
  have hBridge10 : (q11EdgeS004G026082E2AtanDown ^ 2) = N3.frac (1037975422176289662025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1204856571466019052980560885014498344045630176925368689570248679313069796375456690816409133216371103515625 : Int) * (1037975422176289662025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E2AtanP5 * (q11EdgeS004G026082E2AtanDown ^ 2)) = N3.frac (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E2AtanP5 * (q11EdgeS004G026082E2AtanDown ^ 2)) = q11EdgeS004G026082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E2AtanDown ^ 2) 5 q11EdgeS004G026082E2AtanP5 q11EdgeS004G026082E2AtanP6 q11EdgeS004G026082E2AtanP5_exact hBridge19
def q11EdgeS004G026082E2AtanSeries : QI := ⟨((905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Rat) / (9009 * 2 ^ 520)), ((905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G026082E2AtanShifted : QI := ⟨((905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Rat) / (9009 * 2 ^ 520)), ((905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G026082E2AtanPositive : QI := ⟨((905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Rat) / (9009 * 2 ^ 520)), ((905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G026082E2AtanValue : QI := ⟨((-32208410093 : Rat) / 1099511627776), ((-32208410091 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c2d625ccdd792409 : q11EdgeS004G026082E2AtanSeries.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17acb6ea021fcd9b : q11EdgeS004G026082E2AtanSeries.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanSeries_exact : atser q11EdgeS004G026082E2AtanRatio = q11EdgeS004G026082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082E2AtanRatio q11EdgeS004G026082E2AtanDown q11EdgeS004G026082E2AtanUp q11EdgeS004G026082E2AtanH0 q11EdgeS004G026082E2AtanP6 q11EdgeS004G026082E2AtanSeries
    q11EdgeS004G026082E2AtanDown_exact q11EdgeS004G026082E2AtanUp_exact q11EdgeS004G026082E2AtanH0_exact q11EdgeS004G026082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E2AtanDown = N3.frac (32217625955) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082E2AtanUp = N3.frac (8054406489) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G026082E2AtanH0 = N3.frac (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97fbb81351cdf7b8
  have hBridge7 : q11EdgeS004G026082E2AtanP6 = N3.frac (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c363c79edf685d87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32217625955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32217625955 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (32217625955 : Int) * (1788987278617430648114636805334085894058276751049488427547567296866232957185508426021335486439499025098039664747760068282793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (57636922980749750164110594554929728146611317337185071852828641140626737084496240016056175551675754328195799122596933304020284036692315 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanH0) = N3.frac (57636922980749750164110594554929728146611317337185071852828641140626737084496240016056175551675754328195799122596933304020284036692315) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32217625955 : Int) * (1250611508429318042949882800041771042093204970446770543130580071487782574179572412661150624603966700899073806004495820556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (40291733793594098263491948862833837809909437985000882596293223465370539327284504992953856983405219178841722087791079395054647547607421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanP6) = N3.frac (40291733793594098263491948862833837809909437985000882596293223465370539327284504992953856983405219178841722087791079395054647547607421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40291733793594098263491948862833837809909437985000882596293223465370539327284504992953856983405219178841722087791079395054647547607421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (40291733793594098263491948862833837809909437985000882596293223465370539327284504992953856983405219178841722087791079395054647547607421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanP6) / (13 : Rat)) = N3.frac (40291733793594098263491948862833837809909437985000882596293223465370539327284504992953856983405219178841722087791079395054647547607421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((57636922980749750164110594554929728146611317337185071852828641140626737084496240016056175551675754328195799122596933304020284036692315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (40291733793594098263491948862833837809909437985000882596293223465370539327284504992953856983405219178841722087791079395054647547607421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanH0) - ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanP6) / (13 : Rat))) = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((57636922980749750164110594554929728146611317337185071852828641140626737084496240016056175551675754328195799122596933304020284036692315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (40291733793594098263491948862833837809909437985000882596293223465370539327284504992953856983405219178841722087791079395054647547607421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (905823936609385915648829806964659148950634781656611724987253842261469544971607283646178636707656626752208076420183667284777354144727866916752023436901492446095 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanH0) + ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanP6) / (13 : Rat))) = N3.frac (905823936609385915648829806964659148950634781656611724987253842261469544971607283646178636707656626752208076420183667284777354144727866916752023436901492446095) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8054406489 : Int) * 1099511627776 - (32217625955 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G026082E2AtanUp - q11EdgeS004G026082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((905823936609385915648829806964659148950634781656611724987253842261469544971607283646178636707656626752208076420183667284777354144727866916752023436901492446095 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanH0) + ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G026082E2AtanUp - q11EdgeS004G026082E2AtanDown)) = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082E2AtanSeries.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2d625ccdd792409
  have hBridge52 : q11EdgeS004G026082E2AtanSeries.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17acb6ea021fcd9b
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanH0) - ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanP6) / (13 : Rat))) = q11EdgeS004G026082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanH0) + ((q11EdgeS004G026082E2AtanDown * q11EdgeS004G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G026082E2AtanUp - q11EdgeS004G026082E2AtanDown)) = q11EdgeS004G026082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a7adc57695d503db : q11EdgeS004G026082E2AtanShifted.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_556c03fda30b3513 : q11EdgeS004G026082E2AtanShifted.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanShifted_exact : atanS q11EdgeS004G026082E2AtanReduced = q11EdgeS004G026082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082E2AtanReduced q11EdgeS004G026082E2AtanRatio q11EdgeS004G026082E2AtanIndex q11EdgeS004G026082E2AtanSeries q11EdgeS004G026082E2AtanShifted
    q11EdgeS004G026082E2AtanIndex_exact q11EdgeS004G026082E2AtanRatio_exact q11EdgeS004G026082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E2AtanSeries.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2d625ccdd792409
  have hBridge5 : q11EdgeS004G026082E2AtanSeries.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17acb6ea021fcd9b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G026082E2AtanSeries.lo) = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G026082E2AtanSeries.hi) = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G026082E2AtanShifted.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7adc57695d503db
  have hBridge17 : q11EdgeS004G026082E2AtanShifted.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_556c03fda30b3513
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G026082E2AtanSeries.lo) = q11EdgeS004G026082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G026082E2AtanSeries.hi) = q11EdgeS004G026082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G026082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_854f84d913dc8bef : q11EdgeS004G026082E2AtanPositive.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3cd0d06889d1059 : q11EdgeS004G026082E2AtanPositive.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E2AtanPositive_exact : atanP q11EdgeS004G026082E2AtanMagnitude = q11EdgeS004G026082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082E2AtanMagnitude q11EdgeS004G026082E2AtanReduced q11EdgeS004G026082E2AtanShifted q11EdgeS004G026082E2AtanPositive
    q11EdgeS004G026082E2AtanReduced_exact q11EdgeS004G026082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E2AtanMagnitude = N3.frac (151189085459758445719) (5159727091150000000000) := rfl
  have hInt5 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (151189085459758445719 : Int) * 1 ≤ (1 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5008538005690241554281 rfl
  have hBridge8 : q11EdgeS004G026082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082E2AtanShifted.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7adc57695d503db
  have hBridge10 : q11EdgeS004G026082E2AtanShifted.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_556c03fda30b3513
  have hBridge11 : q11EdgeS004G026082E2AtanPositive.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_854f84d913dc8bef
  have hBridge12 : q11EdgeS004G026082E2AtanPositive.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3cd0d06889d1059
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt15 : (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G026082E2AtanShifted.lo = q11EdgeS004G026082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G026082E2AtanShifted.hi = q11EdgeS004G026082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G026082E2AtanValue_exact : atanI q11EdgeS004G026082E2AtanArgument = q11EdgeS004G026082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082E2AtanArgument q11EdgeS004G026082E2AtanMagnitude q11EdgeS004G026082E2AtanPositive q11EdgeS004G026082E2AtanValue
    q11EdgeS004G026082E2AtanMagnitude_exact q11EdgeS004G026082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E2AtanArgument = N3.frac (-151189085459758445719) (5159727091150000000000) := rfl
  have hInt5 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-151189085459758445719 : Int) * 1 < (0 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151189085459758445718 rfl
  have hBridge8 : q11EdgeS004G026082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082E2AtanPositive.lo = N3.frac (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_854f84d913dc8bef
  have hBridge10 : q11EdgeS004G026082E2AtanPositive.hi = N3.frac (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3cd0d06889d1059
  have hBridge11 : (-q11EdgeS004G026082E2AtanPositive.hi) = N3.frac (-905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679) (((9009 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((9009 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (-32208410093 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) ≤ (-905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24611474746719858917666942803950583200220832951735807966082141817587874951825939567453391163889652290181043741388443834921300048520148283941523654757854067294208 rfl
  have hInt14 : (-905823936637509748338626580977175958393841416905100845654522567359559690020872257641205905179320464434707075588362548107250106410392957729646731599225860641679 : Int) * 1099511627776 < ((-32208410093 : Int)+1) * ((9009 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6311006313338472543469029345511552546969338357759711250535218834313404317788802119332678737469869752714187493274481690106915946424575338112216055679473707646975 rfl
  have hBridge15 : (rdn (-q11EdgeS004G026082E2AtanPositive.hi)) = N3.frac (-32208410093) 1099511627776 := root129_rdn_cert (-32208410093 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G026082E2AtanPositive.lo) = N3.frac (-905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345) (((9009 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((9009 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : ((-32208410091 : Int)-1) * ((9009 * 2 ^ 520 : Nat) : Int) < (-905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24611474808121363433373256416153416920411182381536975582620775029786260189769785797607718755095473547543033037805293687581413522790012484849234446437854067294207 rfl
  have hInt19 : (-905823936609385915592985463926737728757434940532724025782719361214258321693144875923175069200040302831974030641184033502902727331049430875206281935917605727345 : Int) * 1099511627776 ≤ (-32208410091 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6311006251936968027762715733308718826778988927958543633996585622115019079844955889178351146264048495352198196857631837446802472154711137204505263999473707646976 rfl
  have hBridge20 : (rup (-q11EdgeS004G026082E2AtanPositive.lo)) = N3.frac (-32208410091) 1099511627776 := root129_rup_cert (-32208410091 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G026082E2AtanValue.lo = N3.frac (-32208410093) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G026082E2AtanValue.hi = N3.frac (-32208410091) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-32208410093 : Int) * 1099511627776 = (-32208410093 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G026082E2AtanPositive.hi)) = q11EdgeS004G026082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-32208410091 : Int) * 1099511627776 = (-32208410091 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G026082E2AtanPositive.lo)) = q11EdgeS004G026082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G026082E2 : EV := ⟨⟨((4236077095 : Rat) / 1099511627776), ((4236077099 : Rat) / 1099511627776)⟩, ⟨((-168225784783 : Rat) / 1099511627776), ((-336451569461 : Rat) / 2199023255552)⟩, ⟨((-32208410093 : Rat) / 1099511627776), ((-32208410091 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082E2AtU_exact : edge q11EdgeS004G026082E2U q11EdgeS004G026082Y = q11EdgeS004G026082E2 := by
  refine q11Edge082_exact q11EdgeS004G026082E2U q11EdgeS004G026082Y q11EdgeS004G026082E2LogArgument q11EdgeS004G026082E2AtanArgument q11EdgeS004G026082E2LogValue q11EdgeS004G026082E2AtanValue q11EdgeS004G026082E2
    q11EdgeS004G026082E2LogArgument_exact q11EdgeS004G026082E2AtanArgument_exact q11EdgeS004G026082E2LogValue_exact q11EdgeS004G026082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E2U = N3.frac (-151189085459758445719) (6015342333485144845000) := rfl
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
  have hInt16 : 0 < (6015342333485144845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6015342333485144844999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-151189085459758445719 : Int) * 1 < (0 : Int) * 6015342333485144845000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151189085459758445718 rfl
  have hBridge19 : q11EdgeS004G026082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082E2LogValue.lo = N3.frac (-168225784783) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G026082E2LogValue.hi = N3.frac (-336451569461) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-168225784783 : Int) * (1099511627776 : Int) = (-168225784783 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.lo) = N3.frac (-168225784783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-336451569461 : Int) * (2199023255552 : Int) = (-336451569461 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.hi) = N3.frac (-336451569461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082E2AtanValue.lo = N3.frac (-32208410093) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082E2AtanValue.hi = N3.frac (-32208410091) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-336451569461 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2535474825013 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2535474825013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-151189085459758445719 : Int) * (-2535474825013 : Int) * (13227877681440267679282170429440000 : Int) = (383336119999956547812630383969347 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.hi) - (1 : Rat))) = N3.frac (383336119999956547812630383969347) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (-32208410093 : Int) * (10334279438625209124439195648 : Int) = (-259666572062064360901484375 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.lo) = N3.frac (-259666572062064360901484375) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((383336119999956547812630383969347 : Int) * 10334279438625209124439195648 + (-259666572062064360901484375 : Int) * 13227877681440267679282170429440000) * (13227877681440267679282170429440000 : Int) = (50962907760514165858730383969347 : Int) * 13227877681440267679282170429440000 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.lo)) = N3.frac (50962907760514165858730383969347) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-168225784783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1267737412559 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1267737412559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-151189085459758445719 : Int) * (-1267737412559 : Int) * (6613938840720133839641085214720000 : Int) = (191668060007915700892952510384921 : Int) * 6015342333485144845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.lo) - (1 : Rat))) = N3.frac (191668060007915700892952510384921) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (-32208410091 : Int) * (10334279438625209124439195648 : Int) = (-259666572045940213741640625 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.hi) = N3.frac (-259666572045940213741640625) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((191668060007915700892952510384921 : Int) * 10334279438625209124439195648 + (-259666572045940213741640625 : Int) * 6613938840720133839641085214720000) * (6613938840720133839641085214720000 : Int) = (25481453898513964098302510384921 : Int) * 6613938840720133839641085214720000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.hi)) = N3.frac (25481453898513964098302510384921) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13227877681440267679282170429440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (4236077095 : Int) * 13227877681440267679282170429440000 ≤ (50962907760514165858730383969347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150248755163481140809118380982272 rfl
  have hInt80 : (50962907760514165858730383969347 : Int) * 1099511627776 < ((4236077095 : Int)+1) * 13227877681440267679282170429440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7077628926276786538473052048457727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.lo))) = N3.frac (4236077095) 1099511627776 := root129_rdn_cert (4236077095 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6613938840720133839641085214720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((4236077099 : Int)-1) * 6613938840720133839641085214720000 < (25481453898513964098302510384921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3306960987592611653849828552605695 rfl
  have hInt84 : (25481453898513964098302510384921 : Int) * 1099511627776 ≤ (4236077099 : Int) * 6613938840720133839641085214720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3306977853127522185791256662114304 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.hi))) = N3.frac (4236077099) 1099511627776 := root129_rup_cert (4236077099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082E2.g.lo = N3.frac (4236077095) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4236077095 : Int) * 1099511627776 = (4236077095 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.lo))) = q11EdgeS004G026082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082E2.g.hi = N3.frac (4236077099) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4236077099 : Int) * 1099511627776 = (4236077099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E2AtanValue.hi))) = q11EdgeS004G026082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082E2.l.lo = N3.frac (-168225784783) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-168225784783 : Int) * 1099511627776 = (-168225784783 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.lo) = q11EdgeS004G026082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082E2.l.hi = N3.frac (-336451569461) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-336451569461 : Int) * 2199023255552 = (-336451569461 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E2LogValue.hi) = q11EdgeS004G026082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082E2.a.lo = N3.frac (-32208410093) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-32208410093 : Int) * 1099511627776 = (-32208410093 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082E2AtanValue.lo = q11EdgeS004G026082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082E2.a.hi = N3.frac (-32208410091) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-32208410091 : Int) * 1099511627776 = (-32208410091 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082E2AtanValue.hi = q11EdgeS004G026082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082E2_exact : edge (q11EdgeS004G026082X - 2) q11EdgeS004G026082Y = q11EdgeS004G026082E2 := by
  rw [q11EdgeS004G026082E2U_exact]
  exact q11EdgeS004G026082E2AtU_exact

end Li2Lean.P0.Q11Data
end
