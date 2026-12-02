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
def q11EdgeS004G026082F02U : Rat := ((26917851415223393356781 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082F02LogArgument : Rat := ((751193508467191281003230485982083883158681961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082F02AtanArgument : Rat := ((26917851415223393356781 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082F02U_exact : q11EdgeS004G026082X + frequencyEdge 2 = q11EdgeS004G026082F02U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 2 + (5 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (26917851415223393356781 : Int) * 6015342333485144845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G026082X + frequencyEdge 2) = N3.frac (26917851415223393356781) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082F02U = N3.frac (26917851415223393356781) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26917851415223393356781 : Int) * 6015342333485144845000 = (26917851415223393356781 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X + frequencyEdge 2) = q11EdgeS004G026082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082F02LogArgument_exact : q11EdgeS004G026082F02U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082F02LogArgument := by
  have hBridge1 : q11EdgeS004G026082F02U = N3.frac (26917851415223393356781) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26917851415223393356781 : Int) * (26917851415223393356781 : Int) * (36184343389018507536765812290630074025000000 : Int) = (724570724812044040594907985982083883158681961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082F02U * q11EdgeS004G026082F02U) = N3.frac (724570724812044040594907985982083883158681961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02U ^ 2) = (q11EdgeS004G026082F02U * q11EdgeS004G026082F02U) := pow_two q11EdgeS004G026082F02U
  have hBridge8 : (q11EdgeS004G026082F02U ^ 2) = N3.frac (724570724812044040594907985982083883158681961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((724570724812044040594907985982083883158681961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (751193508467191281003230485982083883158681961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082F02U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (751193508467191281003230485982083883158681961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082F02LogArgument = N3.frac (751193508467191281003230485982083883158681961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (751193508467191281003230485982083883158681961 : Int) * 36184343389018507536765812290630074025000000 = (751193508467191281003230485982083883158681961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082F02U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082F02AtanArgument_exact : q11EdgeS004G026082F02U / q11EdgeS004G026082Y = q11EdgeS004G026082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G026082F02U = N3.frac (26917851415223393356781) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26917851415223393356781 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (26917851415223393356781 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082F02U / q11EdgeS004G026082Y) = N3.frac (26917851415223393356781) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082F02AtanArgument = N3.frac (26917851415223393356781) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26917851415223393356781 : Int) * 5159727091150000000000 = (26917851415223393356781 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082F02U / q11EdgeS004G026082Y) = q11EdgeS004G026082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082F02LogK : Int := 4
def q11EdgeS004G026082F02LogDown : Rat := ((22291074327 : Rat) / 17179869184)
def q11EdgeS004G026082F02LogUp : Rat := ((1426628756929 : Rat) / 1099511627776)
def q11EdgeS004G026082F02LogY : Rat := ((5111205143 : Rat) / 39470943511)
theorem q11EdgeS004G026082F02LogK_exact : logRed q11EdgeS004G026082F02LogArgument = q11EdgeS004G026082F02LogK := by
  have hBridge1 : q11EdgeS004G026082F02LogArgument = N3.frac (751193508467191281003230485982083883158681961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10077780558034775068011830792276584226183641 : Int) * 751193508467191281003230485982083883158681961 + (-209216545774051586037902272130568991822877548 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082F02LogArgument.num = (751193508467191281003230485982083883158681961 : Int) ∧ q11EdgeS004G026082F02LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (10077780558034775068011830792276584226183641) (-209216545774051586037902272130568991822877548) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 751193508467191281003230485982083883158681961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (751193508467191281003230485982083883158681961 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 751193508467191281003230485982083883158681961 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1157898988448592241176505993300162368800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (751193508467191281003230485982083883158681961 : Int) * 1 * (1157898988448592241176505993300162368800000000 : Int) = (751193508467191281003230485982083883158681961 : Int) * 36184343389018507536765812290630074025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082F02LogArgument / pow2z (5 : Int)) = N3.frac (751193508467191281003230485982083883158681961) (1157898988448592241176505993300162368800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1157898988448592241176505993300162368800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157898988448592241176505993300162368799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (751193508467191281003230485982083883158681961 : Int) * 3 ≤ (4 : Int) * 1157898988448592241176505993300162368800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378015428392795121696332515254397825723954117 rfl
  have hBridge42 : (q11EdgeS004G026082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1157898988448592241176505993300162368800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157898988448592241176505993300162368799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (751193508467191281003230485982083883158681961 : Int) * 3 < (2 : Int) * 1157898988448592241176505993300162368800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62217451495610639343320528654073088123954116 rfl
  have hBridge46 : (q11EdgeS004G026082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G026082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 751193508467191281003230485982083883158681961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G026082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G026082F02LogDown_exact : rdn (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK) = q11EdgeS004G026082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogArgument = N3.frac (751193508467191281003230485982083883158681961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (578949494224296120588252996650081184400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751193508467191281003230485982083883158681961 : Int) * 1 * (578949494224296120588252996650081184400000000 : Int) = (751193508467191281003230485982083883158681961 : Int) * 36184343389018507536765812290630074025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK) = N3.frac (751193508467191281003230485982083883158681961) (578949494224296120588252996650081184400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (578949494224296120588252996650081184400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1426628756928 : Int) * 578949494224296120588252996650081184400000000 ≤ (751193508467191281003230485982083883158681961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224033936024417226592332053523449922597748736 rfl
  have hInt18 : (751193508467191281003230485982083883158681961 : Int) * 1099511627776 < ((1426628756928 : Int)+1) * 578949494224296120588252996650081184400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354915558199878893995920943126631261802251263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK)) = N3.frac (1426628756928) 1099511627776 := root129_rdn_cert (1426628756928 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F02LogDown = N3.frac (22291074327) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426628756928 : Int) * 17179869184 = (22291074327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK)) = q11EdgeS004G026082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F02LogUp_exact : rup (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK) = q11EdgeS004G026082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogArgument = N3.frac (751193508467191281003230485982083883158681961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (578949494224296120588252996650081184400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751193508467191281003230485982083883158681961 : Int) * 1 * (578949494224296120588252996650081184400000000 : Int) = (751193508467191281003230485982083883158681961 : Int) * 36184343389018507536765812290630074025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK) = N3.frac (751193508467191281003230485982083883158681961) (578949494224296120588252996650081184400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (578949494224296120588252996650081184400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1426628756929 : Int)-1) * 578949494224296120588252996650081184400000000 < (751193508467191281003230485982083883158681961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224033936024417226592332053523449922597748735 rfl
  have hInt18 : (751193508467191281003230485982083883158681961 : Int) * 1099511627776 ≤ (1426628756929 : Int) * 578949494224296120588252996650081184400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354915558199878893995920943126631261802251264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK)) = N3.frac (1426628756929) 1099511627776 := root129_rup_cert (1426628756929 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F02LogUp = N3.frac (1426628756929) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426628756929 : Int) * 1099511627776 = (1426628756929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082F02LogArgument / pow2z q11EdgeS004G026082F02LogK)) = q11EdgeS004G026082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F02LogY_exact : logCoordinate q11EdgeS004G026082F02LogDown = q11EdgeS004G026082F02LogY := by
  have hBridge1 : q11EdgeS004G026082F02LogDown = N3.frac (22291074327) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((22291074327 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (5111205143 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082F02LogDown - (1 : Rat)) = N3.frac (5111205143) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((22291074327 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (39470943511 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082F02LogDown + (1 : Rat)) = N3.frac (39470943511) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5111205143 : Int) * 17179869184 * (39470943511 : Int) = (5111205143 : Int) * 17179869184 * (39470943511 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082F02LogDown - (1 : Rat)) / (q11EdgeS004G026082F02LogDown + (1 : Rat))) = N3.frac (5111205143) (39470943511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082F02LogDown = ((q11EdgeS004G026082F02LogDown - (1 : Rat)) / (q11EdgeS004G026082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082F02LogDown = N3.frac (5111205143) (39470943511) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt23 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5111205143 : Int) * 39470943511 = (5111205143 : Int) * 39470943511 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082F02LogDown = q11EdgeS004G026082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082F02LogH0 : Rat := ((2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428 : Rat) / 2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315)
def q11EdgeS004G026082F02LogH1 : Rat := ((624898492646354951628199340609699653383166470937293850379657226229997379810570633038537 : Rat) / 1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515)
def q11EdgeS004G026082F02LogH2 : Rat := ((241126185216184914061193488676952403505890845673479959254855489568 : Rat) / 1191175085004903291097171095396456589096332396731192041662298256715)
def q11EdgeS004G026082F02LogH3 : Rat := ((22133838263296350643132572891781065203654605 : Rat) / 152915173186084372730293674972604588232644383)
def q11EdgeS004G026082F02LogH4 : Rat := ((1579329905478049993852 : Rat) / 14021598434836977064089)
def q11EdgeS004G026082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F02LogP1 : Rat := ((26124418013829650449 : Rat) / 1557955381648553007121)
def q11EdgeS004G026082F02LogP2 : Rat := ((682485216561307138438386595541525901601 : Rat) / 2427224971207688456036407539247691876708641)
def q11EdgeS004G026082F02LogP3 : Rat := ((17829529085706642292601222170655097351117838301221399468849 : Rat) / 3781508206364772352689432048877639965385182211845054100515232561)
def q11EdgeS004G026082F02LogP4 : Rat := ((465786070824734303553994060361215978601644196743543273383585179294775934363201 : Rat) / 5891421060854164054403142623560107341749684017137614246680449343476446613903204066881)
def q11EdgeS004G026082F02LogP5 : Rat := ((12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249 : Rat) / 9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601)
def q11EdgeS004G026082F02LogP6 : Rat := ((317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801 : Rat) / 14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721)
theorem q11EdgeS004G026082F02LogH6_exact : hsum (q11EdgeS004G026082F02LogY ^ 2) 6 0 = q11EdgeS004G026082F02LogH6 := by
  have hBridge1 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt2 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge6 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge8 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082F02LogH5_exact : hsum (q11EdgeS004G026082F02LogY ^ 2) 5 1 = q11EdgeS004G026082F02LogH5 := by
  have hBridge1 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt2 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge6 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge8 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26124418013829650449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1557955381648553007121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH6)) = q11EdgeS004G026082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 5 0 q11EdgeS004G026082F02LogH6 q11EdgeS004G026082F02LogH5 q11EdgeS004G026082F02LogH6_exact hBridge32
theorem q11EdgeS004G026082F02LogH4_exact : hsum (q11EdgeS004G026082F02LogY ^ 2) 4 2 = q11EdgeS004G026082F02LogH4 := by
  have hBridge1 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt2 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge6 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge8 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogH4 = N3.frac (1579329905478049993852) (14021598434836977064089) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26124418013829650449 : Int) * (1 : Int) * (1557955381648553007121 : Int) = (2374947092166331859 : Int) * 1557955381648553007121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH5) = N3.frac (2374947092166331859) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14021598434836977064089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1557955381648553007121 + (2374947092166331859 : Int) * 9) * (14021598434836977064089 : Int) = (1579329905478049993852 : Int) * 9 * 1557955381648553007121 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH5)) = N3.frac (1579329905478049993852) (14021598434836977064089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14021598434836977064089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14021598434836977064089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1579329905478049993852 : Int) * 14021598434836977064089 = (1579329905478049993852 : Int) * 14021598434836977064089 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH5)) = q11EdgeS004G026082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 4 1 q11EdgeS004G026082F02LogH5 q11EdgeS004G026082F02LogH4 q11EdgeS004G026082F02LogH5_exact hBridge32
theorem q11EdgeS004G026082F02LogH3_exact : hsum (q11EdgeS004G026082F02LogY ^ 2) 3 3 = q11EdgeS004G026082F02LogH3 := by
  have hBridge1 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt2 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge6 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge8 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogH3 = N3.frac (22133838263296350643132572891781065203654605) (152915173186084372730293674972604588232644383) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F02LogH4 = N3.frac (1579329905478049993852) (14021598434836977064089) := rfl
  have hInt19 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14021598434836977064089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21845024740869196104327667853229226890377769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26124418013829650449 : Int) * (1579329905478049993852 : Int) * (21845024740869196104327667853229226890377769 : Int) = (41259074632450648400700719793119759039548 : Int) * 1557955381648553007121 * 14021598434836977064089 := rfl
  have hBridge23 : ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH4) = N3.frac (41259074632450648400700719793119759039548) (21845024740869196104327667853229226890377769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21845024740869196104327667853229226890377769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152915173186084372730293674972604588232644383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21845024740869196104327667853229226890377769 + (41259074632450648400700719793119759039548 : Int) * 7) * (152915173186084372730293674972604588232644383 : Int) = (22133838263296350643132572891781065203654605 : Int) * 7 * 21845024740869196104327667853229226890377769 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH4)) = N3.frac (22133838263296350643132572891781065203654605) (152915173186084372730293674972604588232644383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152915173186084372730293674972604588232644383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152915173186084372730293674972604588232644383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22133838263296350643132572891781065203654605 : Int) * 152915173186084372730293674972604588232644383 = (22133838263296350643132572891781065203654605 : Int) * 152915173186084372730293674972604588232644383 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH4)) = q11EdgeS004G026082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 3 2 q11EdgeS004G026082F02LogH4 q11EdgeS004G026082F02LogH3 q11EdgeS004G026082F02LogH4_exact hBridge32
theorem q11EdgeS004G026082F02LogH2_exact : hsum (q11EdgeS004G026082F02LogY ^ 2) 2 4 = q11EdgeS004G026082F02LogH2 := by
  have hBridge1 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt2 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge6 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge8 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogH2 = N3.frac (241126185216184914061193488676952403505890845673479959254855489568) (1191175085004903291097171095396456589096332396731192041662298256715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F02LogH3 = N3.frac (22133838263296350643132572891781065203654605) (152915173186084372730293674972604588232644383) := rfl
  have hInt19 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152915173186084372730293674972604588232644383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238235017000980658219434219079291317819266479346238408332459651343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26124418013829650449 : Int) * (22133838263296350643132572891781065203654605 : Int) * (238235017000980658219434219079291317819266479346238408332459651343 : Int) = (578233643040851168351853919532217137324873265448310184479167645 : Int) * 1557955381648553007121 * 152915173186084372730293674972604588232644383 := rfl
  have hBridge23 : ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH3) = N3.frac (578233643040851168351853919532217137324873265448310184479167645) (238235017000980658219434219079291317819266479346238408332459651343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238235017000980658219434219079291317819266479346238408332459651343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1191175085004903291097171095396456589096332396731192041662298256715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238235017000980658219434219079291317819266479346238408332459651343 + (578233643040851168351853919532217137324873265448310184479167645 : Int) * 5) * (1191175085004903291097171095396456589096332396731192041662298256715 : Int) = (241126185216184914061193488676952403505890845673479959254855489568 : Int) * 5 * 238235017000980658219434219079291317819266479346238408332459651343 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH3)) = N3.frac (241126185216184914061193488676952403505890845673479959254855489568) (1191175085004903291097171095396456589096332396731192041662298256715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1191175085004903291097171095396456589096332396731192041662298256715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1191175085004903291097171095396456589096332396731192041662298256715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241126185216184914061193488676952403505890845673479959254855489568 : Int) * 1191175085004903291097171095396456589096332396731192041662298256715 = (241126185216184914061193488676952403505890845673479959254855489568 : Int) * 1191175085004903291097171095396456589096332396731192041662298256715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH3)) = q11EdgeS004G026082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 2 3 q11EdgeS004G026082F02LogH3 q11EdgeS004G026082F02LogH2 q11EdgeS004G026082F02LogH3_exact hBridge32
theorem q11EdgeS004G026082F02LogH1_exact : hsum (q11EdgeS004G026082F02LogY ^ 2) 1 5 = q11EdgeS004G026082F02LogH1 := by
  have hBridge1 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt2 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge6 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge8 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogH1 = N3.frac (624898492646354951628199340609699653383166470937293850379657226229997379810570633038537) (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F02LogH2 = N3.frac (241126185216184914061193488676952403505890845673479959254855489568) (1191175085004903291097171095396456589096332396731192041662298256715) := rfl
  have hInt19 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1191175085004903291097171095396456589096332396731192041662298256715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26124418013829650449 : Int) * (241126185216184914061193488676952403505890845673479959254855489568 : Int) * (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) = (6299281256667725915869365135888382499449649137844354478210045164970485350734206016032 : Int) * 1557955381648553007121 * 1191175085004903291097171095396456589096332396731192041662298256715 := rfl
  have hBridge23 : ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH2) = N3.frac (6299281256667725915869365135888382499449649137844354478210045164970485350734206016032) (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 + (6299281256667725915869365135888382499449649137844354478210045164970485350734206016032 : Int) * 3) * (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) = (624898492646354951628199340609699653383166470937293850379657226229997379810570633038537 : Int) * 3 * 1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH2)) = N3.frac (624898492646354951628199340609699653383166470937293850379657226229997379810570633038537) (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (624898492646354951628199340609699653383166470937293850379657226229997379810570633038537 : Int) * 1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 = (624898492646354951628199340609699653383166470937293850379657226229997379810570633038537 : Int) * 1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH2)) = q11EdgeS004G026082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 1 4 q11EdgeS004G026082F02LogH2 q11EdgeS004G026082F02LogH1 q11EdgeS004G026082F02LogH2_exact hBridge32
theorem q11EdgeS004G026082F02LogH0_exact : hsum (q11EdgeS004G026082F02LogY ^ 2) 0 6 = q11EdgeS004G026082F02LogH0 := by
  have hBridge1 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt2 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge6 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge8 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F02LogH0 = N3.frac (2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428) (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F02LogH1 = N3.frac (624898492646354951628199340609699653383166470937293850379657226229997379810570633038537) (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515) := rfl
  have hInt19 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26124418013829650449 : Int) * (624898492646354951628199340609699653383166470937293850379657226229997379810570633038537 : Int) * (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) = (16325109438105430652110946116410468891361391795516368889987315423500981068273885876989432386613617456353113 : Int) * 1557955381648553007121 * 1855797634169061677136989926421433812651150465398348487704341543195080683379509281067515 := rfl
  have hBridge23 : ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH1) = N3.frac (16325109438105430652110946116410468891361391795516368889987315423500981068273885876989432386613617456353113) (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 + (16325109438105430652110946116410468891361391795516368889987315423500981068273885876989432386613617456353113 : Int) * 1) * (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) = (2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428 : Int) * 1 * 2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH1)) = N3.frac (2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428) (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428 : Int) * 2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 = (2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428 : Int) * 2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F02LogY ^ 2) * q11EdgeS004G026082F02LogH1)) = q11EdgeS004G026082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 0 5 q11EdgeS004G026082F02LogH1 q11EdgeS004G026082F02LogH0 q11EdgeS004G026082F02LogH1_exact hBridge32
theorem q11EdgeS004G026082F02LogP0_exact : (q11EdgeS004G026082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F02LogP0 := by
  have hBridge1 : q11EdgeS004G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082F02LogP1_exact : (q11EdgeS004G026082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F02LogP1 := by
  have hBridge1 : q11EdgeS004G026082F02LogP1 = N3.frac (26124418013829650449) (1557955381648553007121) := rfl
  have hBridge2 : q11EdgeS004G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt4 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge8 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge10 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26124418013829650449 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 1 * 1557955381648553007121 := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogP0 * (q11EdgeS004G026082F02LogY ^ 2)) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26124418013829650449 : Int) * 1557955381648553007121 = (26124418013829650449 : Int) * 1557955381648553007121 := rfl
  have hBridge19 : (q11EdgeS004G026082F02LogP0 * (q11EdgeS004G026082F02LogY ^ 2)) = q11EdgeS004G026082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 0 q11EdgeS004G026082F02LogP0 q11EdgeS004G026082F02LogP1 q11EdgeS004G026082F02LogP0_exact hBridge19
theorem q11EdgeS004G026082F02LogP2_exact : (q11EdgeS004G026082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F02LogP2 := by
  have hBridge1 : q11EdgeS004G026082F02LogP2 = N3.frac (682485216561307138438386595541525901601) (2427224971207688456036407539247691876708641) := rfl
  have hBridge2 : q11EdgeS004G026082F02LogP1 = N3.frac (26124418013829650449) (1557955381648553007121) := rfl
  have hBridge3 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt4 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge8 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge10 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge9.trans hBridge8
  have hInt11 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2427224971207688456036407539247691876708641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26124418013829650449 : Int) * (26124418013829650449 : Int) * (2427224971207688456036407539247691876708641 : Int) = (682485216561307138438386595541525901601 : Int) * 1557955381648553007121 * 1557955381648553007121 := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogP1 * (q11EdgeS004G026082F02LogY ^ 2)) = N3.frac (682485216561307138438386595541525901601) (2427224971207688456036407539247691876708641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2427224971207688456036407539247691876708641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2427224971207688456036407539247691876708641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (682485216561307138438386595541525901601 : Int) * 2427224971207688456036407539247691876708641 = (682485216561307138438386595541525901601 : Int) * 2427224971207688456036407539247691876708641 := rfl
  have hBridge19 : (q11EdgeS004G026082F02LogP1 * (q11EdgeS004G026082F02LogY ^ 2)) = q11EdgeS004G026082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 1 q11EdgeS004G026082F02LogP1 q11EdgeS004G026082F02LogP2 q11EdgeS004G026082F02LogP1_exact hBridge19
theorem q11EdgeS004G026082F02LogP3_exact : (q11EdgeS004G026082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F02LogP3 := by
  have hBridge1 : q11EdgeS004G026082F02LogP3 = N3.frac (17829529085706642292601222170655097351117838301221399468849) (3781508206364772352689432048877639965385182211845054100515232561) := rfl
  have hBridge2 : q11EdgeS004G026082F02LogP2 = N3.frac (682485216561307138438386595541525901601) (2427224971207688456036407539247691876708641) := rfl
  have hBridge3 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt4 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge8 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge10 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge9.trans hBridge8
  have hInt11 : (2427224971207688456036407539247691876708641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3781508206364772352689432048877639965385182211845054100515232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (682485216561307138438386595541525901601 : Int) * (26124418013829650449 : Int) * (3781508206364772352689432048877639965385182211845054100515232561 : Int) = (17829529085706642292601222170655097351117838301221399468849 : Int) * 2427224971207688456036407539247691876708641 * 1557955381648553007121 := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogP2 * (q11EdgeS004G026082F02LogY ^ 2)) = N3.frac (17829529085706642292601222170655097351117838301221399468849) (3781508206364772352689432048877639965385182211845054100515232561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3781508206364772352689432048877639965385182211845054100515232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3781508206364772352689432048877639965385182211845054100515232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17829529085706642292601222170655097351117838301221399468849 : Int) * 3781508206364772352689432048877639965385182211845054100515232561 = (17829529085706642292601222170655097351117838301221399468849 : Int) * 3781508206364772352689432048877639965385182211845054100515232561 := rfl
  have hBridge19 : (q11EdgeS004G026082F02LogP2 * (q11EdgeS004G026082F02LogY ^ 2)) = q11EdgeS004G026082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 2 q11EdgeS004G026082F02LogP2 q11EdgeS004G026082F02LogP3 q11EdgeS004G026082F02LogP2_exact hBridge19
theorem q11EdgeS004G026082F02LogP4_exact : (q11EdgeS004G026082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F02LogP4 := by
  have hBridge1 : q11EdgeS004G026082F02LogP4 = N3.frac (465786070824734303553994060361215978601644196743543273383585179294775934363201) (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881) := rfl
  have hBridge2 : q11EdgeS004G026082F02LogP3 = N3.frac (17829529085706642292601222170655097351117838301221399468849) (3781508206364772352689432048877639965385182211845054100515232561) := rfl
  have hBridge3 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt4 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge8 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge10 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge9.trans hBridge8
  have hInt11 : (3781508206364772352689432048877639965385182211845054100515232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17829529085706642292601222170655097351117838301221399468849 : Int) * (26124418013829650449 : Int) * (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 : Int) = (465786070824734303553994060361215978601644196743543273383585179294775934363201 : Int) * 3781508206364772352689432048877639965385182211845054100515232561 * 1557955381648553007121 := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogP3 * (q11EdgeS004G026082F02LogY ^ 2)) = N3.frac (465786070824734303553994060361215978601644196743543273383585179294775934363201) (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (465786070824734303553994060361215978601644196743543273383585179294775934363201 : Int) * 5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 = (465786070824734303553994060361215978601644196743543273383585179294775934363201 : Int) * 5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 := rfl
  have hBridge19 : (q11EdgeS004G026082F02LogP3 * (q11EdgeS004G026082F02LogY ^ 2)) = q11EdgeS004G026082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 3 q11EdgeS004G026082F02LogP3 q11EdgeS004G026082F02LogP4 q11EdgeS004G026082F02LogP3_exact hBridge19
theorem q11EdgeS004G026082F02LogP5_exact : (q11EdgeS004G026082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F02LogP5 := by
  have hBridge1 : q11EdgeS004G026082F02LogP5 = N3.frac (12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249) (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601) := rfl
  have hBridge2 : q11EdgeS004G026082F02LogP4 = N3.frac (465786070824734303553994060361215978601644196743543273383585179294775934363201) (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881) := rfl
  have hBridge3 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt4 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge8 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge10 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge9.trans hBridge8
  have hInt11 : (5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (465786070824734303553994060361215978601644196743543273383585179294775934363201 : Int) * (26124418013829650449 : Int) * (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 : Int) = (12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249 : Int) * 5891421060854164054403142623560107341749684017137614246680449343476446613903204066881 * 1557955381648553007121 := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogP4 * (q11EdgeS004G026082F02LogY ^ 2)) = N3.frac (12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249) (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249 : Int) * 9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 = (12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249 : Int) * 9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 := rfl
  have hBridge19 : (q11EdgeS004G026082F02LogP4 * (q11EdgeS004G026082F02LogY ^ 2)) = q11EdgeS004G026082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 4 q11EdgeS004G026082F02LogP4 q11EdgeS004G026082F02LogP5 q11EdgeS004G026082F02LogP4_exact hBridge19
theorem q11EdgeS004G026082F02LogP6_exact : (q11EdgeS004G026082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F02LogP6 := by
  have hBridge1 : q11EdgeS004G026082F02LogP6 = N3.frac (317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801) (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721) := rfl
  have hBridge2 : q11EdgeS004G026082F02LogP5 = N3.frac (12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249) (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601) := rfl
  have hBridge3 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hInt4 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge8 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge10 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge9.trans hBridge8
  have hInt11 : (9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12168390019244622228502658963844833465886232143656766332593641131101900249708570246038437238727249 : Int) * (26124418013829650449 : Int) * (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 : Int) = (317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801 : Int) * 9178571147315372190047112828003750199359083088734549532084218460731343762560885844820878881453589353259601 * 1557955381648553007121 := rfl
  have hBridge15 : (q11EdgeS004G026082F02LogP5 * (q11EdgeS004G026082F02LogY ^ 2)) = N3.frac (317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801) (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801 : Int) * 14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 = (317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801 : Int) * 14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 := rfl
  have hBridge19 : (q11EdgeS004G026082F02LogP5 * (q11EdgeS004G026082F02LogY ^ 2)) = q11EdgeS004G026082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02LogY ^ 2) 5 q11EdgeS004G026082F02LogP5 q11EdgeS004G026082F02LogP6 q11EdgeS004G026082F02LogP5_exact hBridge19
def q11EdgeS004G026082F02LogPositive : QI := ⟨((3334859189589 : Rat) / 1099511627776), ((3334859189603 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082F02LogPositive_exact : logPos q11EdgeS004G026082F02LogArgument q11EdgeS004G026082F02LogK = q11EdgeS004G026082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082F02LogArgument q11EdgeS004G026082F02LogK q11EdgeS004G026082F02LogDown q11EdgeS004G026082F02LogUp q11EdgeS004G026082F02LogY q11EdgeS004G026082F02LogH0 q11EdgeS004G026082F02LogP6 q11EdgeS004G026082F02LogPositive
    q11EdgeS004G026082F02LogDown_exact q11EdgeS004G026082F02LogUp_exact q11EdgeS004G026082F02LogY_exact q11EdgeS004G026082F02LogH0_exact q11EdgeS004G026082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F02LogDown = N3.frac (22291074327) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G026082F02LogUp = N3.frac (1426628756929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F02LogY = N3.frac (5111205143) (39470943511) := rfl
  have hBridge7 : q11EdgeS004G026082F02LogH0 = N3.frac (2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428) (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315) := rfl
  have hBridge8 : q11EdgeS004G026082F02LogP6 = N3.frac (317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801) (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (22291074327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22291074326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (39470943511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39470943510 rfl
  have hInt15 : (0 : Int) * 39470943511 ≤ (5111205143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5111205143 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G026082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5111205143 : Int) * (2907575020842447670516951486937591781689472564746899471496516130553874266274952926995566280044494263733127428 : Int) * (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 : Int) = (14861212400188250726254611908716916434605765401891753072016975153069421588359890852542641908760797349626759289467962204 : Int) * 39470943511 * 2891249911404342239864840540821181312798111172951383102606528815130373285206679041118576847657880646276774315 := rfl
  have hBridge21 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0) = N3.frac (14861212400188250726254611908716916434605765401891753072016975153069421588359890852542641908760797349626759289467962204) (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14861212400188250726254611908716916434605765401891753072016975153069421588359890852542641908760797349626759289467962204 : Int) * (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 : Int) = (29722424800376501452509223817433832869211530803783506144033950306138843176719781705085283817521594699253518578935924408 : Int) * 1 * 114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) = N3.frac (29722424800376501452509223817433832869211530803783506144033950306138843176719781705085283817521594699253518578935924408) (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (564426768327987391799734809918792231511282647019811823099104640126264467460964045077994228248731424182401157585399963306455385071694069431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5111205143 : Int) * (317892107418059135842748485326176494740231244873749168749444336064340575120979329943006319113549954895904619321384801 : Int) * (564426768327987391799734809918792231511282647019811823099104640126264467460964045077994228248731424182401157585399963306455385071694069431 : Int) = (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543 : Int) * 39470943511 * 14299804314804117726167085793906960642537112900579728508205729273636477563576933292173468365022064196847953518518564791914618721 := rfl
  have hBridge31 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) = N3.frac (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543) (564426768327987391799734809918792231511282647019811823099104640126264467460964045077994228248731424182401157585399963306455385071694069431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (39470943511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5111205143 : Int) * (5111205143 : Int) * (1557955381648553007121 : Int) = (26124418013829650449 : Int) * 39470943511 * 39470943511 := rfl
  have hBridge36 : (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) = N3.frac (26124418013829650449) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G026082F02LogY ^ 2) = (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogY) := pow_two q11EdgeS004G026082F02LogY
  have hBridge38 : (q11EdgeS004G026082F02LogY ^ 2) = N3.frac (26124418013829650449) (1557955381648553007121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1557955381648553007121 - (26124418013829650449 : Int) * 1) * (1557955381648553007121 : Int) = (1531830963634723356672 : Int) * 1 * 1557955381648553007121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2)) = N3.frac (1531830963634723356672) (1557955381648553007121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (564426768327987391799734809918792231511282647019811823099104640126264467460964045077994228248731424182401157585399963306455385071694069431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1557955381648553007121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (554962234871071222903585582238866584799677363912896279830586671704520925117902355394567294430692172922469325899695650117098143735812718592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1531830963634723356672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543 : Int) * 1557955381648553007121 * (554962234871071222903585582238866584799677363912896279830586671704520925117902355394567294430692172922469325899695650117098143735812718592 : Int) = (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543 : Int) * 564426768327987391799734809918792231511282647019811823099104640126264467460964045077994228248731424182401157585399963306455385071694069431 * (1531830963634723356672 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))) = N3.frac (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543) (554962234871071222903585582238866584799677363912896279830586671704520925117902355394567294430692172922469325899695650117098143735812718592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (554962234871071222903585582238866584799677363912896279830586671704520925117902355394567294430692172922469325899695650117098143735812718592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543 : Int) * (277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 : Int) = (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543 : Int) * 1 * 554962234871071222903585582238866584799677363912896279830586671704520925117902355394567294430692172922469325899695650117098143735812718592 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2)))) = N3.frac (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543) (277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G026082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G026082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G026082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G026082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1426628756929 : Int) * 17179869184 - (22291074327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS004G026082F02LogUp - q11EdgeS004G026082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1426628756928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (22291074327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1426628756928 : Int) = (1 : Int) * 1099511627776 * (22291074327 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G026082F02LogUp - q11EdgeS004G026082F02LogDown) / q11EdgeS004G026082F02LogDown) = N3.frac (1) (1426628756928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((29722424800376501452509223817433832869211530803783506144033950306138843176719781705085283817521594699253518578935924408 : Int) * 277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 - (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543 : Int) * 114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965) * (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) = (7588288437082950800408495244177709960311979665738331824932982760527428082624005974265023596087395547867579325180327307130938527409746429681 : Int) * 114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 * 277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) = N3.frac (7588288437082950800408495244177709960311979665738331824932982760527428082624005974265023596087395547867579325180327307130938527409746429681) (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G026082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7588288437082950800408495244177709960311979665738331824932982760527428082624005974265023596087395547867579325180327307130938527409746429681 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080) * (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 : Int) = (8427533646096237090285610494820325445937153843317826332940226413932317929726483362385215730387085896395636753348353443988054666575289012693664202780903969 : Int) * 29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) + ((q11EdgeS004G026082F02LogK : Rat) * L2.lo)) = N3.frac (8427533646096237090285610494820325445937153843317826332940226413932317929726483362385215730387085896395636753348353443988054666575289012693664202780903969) (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((29722424800376501452509223817433832869211530803783506144033950306138843176719781705085283817521594699253518578935924408 : Int) * 277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 + (1624811774354292306197591697454613332441982387807999137004134768884277926461927398401387795134675730451365719912919164753231543 : Int) * 114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965) * (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) = (7588288437424161273022896628479204216777448465551148126372662579298296384089704338822028349751686984845861228575114108312651552007925053711 : Int) * 114120361929224547229816333261775537149743067455061993592302215721804726040736320391898993006616659643170731458660719965 * 277481117435535611451792791119433292399838681956448139915293335852260462558951177697283647215346086461234662949847825058549071867906359296 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) = N3.frac (7588288437424161273022896628479204216777448465551148126372662579298296384089704338822028349751686984845861228575114108312651552007925053711) (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1426628756928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7588288437424161273022896628479204216777448465551148126372662579298296384089704338822028349751686984845861228575114108312651552007925053711 : Int) * 1426628756928 + (1 : Int) * 29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080) * (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) = (7588288437444583907285134249187223739587696921340772273436088129803775533001099686007161768911794654774975864607454996702624309016653773071 : Int) * 29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 * 1426628756928 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) + ((q11EdgeS004G026082F02LogUp - q11EdgeS004G026082F02LogDown) / q11EdgeS004G026082F02LogDown)) = N3.frac (7588288437444583907285134249187223739587696921340772273436088129803775533001099686007161768911794654774975864607454996702624309016653773071) (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G026082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7588288437444583907285134249187223739587696921340772273436088129803775533001099686007161768911794654774975864607454996702624309016653773071 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080) * (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 : Int) = (8427533646130725110895769517564736793906730700681775386829599965844440243144062718845795370498928872158982058911095014068373531402048678174715705979958751 : Int) * 29135517330731239202438243067540495701983061605427054691105800264487348568689873658214782957611339078429639609734021631147652546130167726080 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) + ((q11EdgeS004G026082F02LogUp - q11EdgeS004G026082F02LogDown) / q11EdgeS004G026082F02LogDown)) + ((q11EdgeS004G026082F02LogK : Rat) * L2.hi)) = N3.frac (8427533646130725110895769517564736793906730700681775386829599965844440243144062718845795370498928872158982058911095014068373531402048678174715705979958751) (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3334859189589 : Int) * 2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 ≤ (8427533646096237090285610494820325445937153843317826332940226413932317929726483362385215730387085896395636753348353443988054666575289012693664202780903969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225275043044019280801810435729227211217014794182125721704501499297899615041633766355523214134869022854605351551305090710386441590942041573068843929042944 rfl
  have hInt114 : (8427533646096237090285610494820325445937153843317826332940226413932317929726483362385215730387085896395636753348353443988054666575289012693664202780903969 : Int) * 1099511627776 < ((3334859189589 : Int)+1) * 2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2553304414308737143380913855837668817490781455725086983059464132615032644393054196959942995048951613744900989403859020536452370868065958426931156070957055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) + ((q11EdgeS004G026082F02LogK : Rat) * L2.lo))) = N3.frac (3334859189589) 1099511627776 := root129_rdn_cert (3334859189589 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3334859189603 : Int)-1) * 2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 < (8427533646130725110895769517564736793906730700681775386829599965844440243144062718845795370498928872158982058911095014068373531402048678174715705979958751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2023721777306369586347522658315381804189860246828618451593390417003304078017152319111195471612713821519114335367545771292513916236014408057463545345867775 rfl
  have hInt118 : (8427533646130725110895769517564736793906730700681775386829599965844440243144062718845795370498928872158982058911095014068373531402048678174715705979958751 : Int) * 1099511627776 ≤ (3334859189603 : Int) * 2778579457352756424182724291566896028707796249907212704763965631912932259434687963315466209183820636599506340955164111246838812459008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 754857680046386837835201633251514224517936003078594253170575214909628181417535644204270737571106815080392005587618339954324896222993591942536454654132224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) + ((q11EdgeS004G026082F02LogUp - q11EdgeS004G026082F02LogDown) / q11EdgeS004G026082F02LogDown)) + ((q11EdgeS004G026082F02LogK : Rat) * L2.hi))) = N3.frac (3334859189603) 1099511627776 := root129_rup_cert (3334859189603 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G026082F02LogPositive.lo = N3.frac (3334859189589) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G026082F02LogPositive.hi = N3.frac (3334859189603) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3334859189589 : Int) * 1099511627776 = (3334859189589 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) + ((q11EdgeS004G026082F02LogK : Rat) * L2.lo))) = q11EdgeS004G026082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3334859189603 : Int) * 1099511627776 = (3334859189603 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082F02LogY * q11EdgeS004G026082F02LogP6) / ((1 : Rat) - (q11EdgeS004G026082F02LogY ^ 2))))) + ((q11EdgeS004G026082F02LogUp - q11EdgeS004G026082F02LogDown) / q11EdgeS004G026082F02LogDown)) + ((q11EdgeS004G026082F02LogK : Rat) * L2.hi))) = q11EdgeS004G026082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G026082F02LogValue : QI := ⟨((3334859189589 : Rat) / 1099511627776), ((3334859189603 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082F02LogValue_exact : logI q11EdgeS004G026082F02LogArgument = q11EdgeS004G026082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082F02LogArgument q11EdgeS004G026082F02LogK q11EdgeS004G026082F02LogPositive q11EdgeS004G026082F02LogValue q11EdgeS004G026082F02LogK_exact q11EdgeS004G026082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F02LogArgument = N3.frac (751193508467191281003230485982083883158681961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (751193508467191281003230485982083883158681961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751193508467191281003230485982083883158681960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F02LogPositive.lo = N3.frac (3334859189589) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G026082F02LogPositive.hi = N3.frac (3334859189603) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G026082F02LogValue.lo = N3.frac (3334859189589) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G026082F02LogValue.hi = N3.frac (3334859189603) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3334859189589 : Int) * 1099511627776 = (3334859189589 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G026082F02LogPositive.lo = q11EdgeS004G026082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3334859189603 : Int) * 1099511627776 = (3334859189603 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G026082F02LogPositive.hi = q11EdgeS004G026082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082F02AtanMagnitude : Rat := ((26917851415223393356781 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082F02AtanReduced : Rat := ((5159727091150000000000 : Rat) / 26917851415223393356781)
def q11EdgeS004G026082F02AtanRatio : Rat := ((-369349591213140785693 : Rat) / 6637125456002563142772)
def q11EdgeS004G026082F02AtanDown : Rat := ((-30593377581 : Rat) / 549755813888)
def q11EdgeS004G026082F02AtanUp : Rat := ((-61186755161 : Rat) / 1099511627776)
def q11EdgeS004G026082F02AtanIndex : Nat := 1
theorem q11EdgeS004G026082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082F02AtanArgument = q11EdgeS004G026082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082F02AtanArgument = N3.frac (26917851415223393356781) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (26917851415223393356781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26917851415223393356781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082F02AtanMagnitude = N3.frac (26917851415223393356781) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26917851415223393356781 : Int) * 5159727091150000000000 = (26917851415223393356781 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082F02AtanArgument = q11EdgeS004G026082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082F02AtanMagnitude = q11EdgeS004G026082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G026082F02AtanMagnitude = N3.frac (26917851415223393356781) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (26917851415223393356781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21758124324073393356780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (26917851415223393356781 : Int) = (5159727091150000000000 : Int) * 1 * (26917851415223393356781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082F02AtanMagnitude) = N3.frac (5159727091150000000000) (26917851415223393356781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082F02AtanReduced = N3.frac (5159727091150000000000) (26917851415223393356781) := rfl
  have hInt14 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 26917851415223393356781 = (5159727091150000000000 : Int) * 26917851415223393356781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082F02AtanMagnitude) = q11EdgeS004G026082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082F02AtanIndex_exact : atIdx q11EdgeS004G026082F02AtanReduced = q11EdgeS004G026082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G026082F02AtanReduced = N3.frac (5159727091150000000000) (26917851415223393356781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26917851415223393356781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26917851415223393356780 rfl
  have hInt12 : (1 : Int) * 26917851415223393356781 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14359965313976606643219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26917851415223393356781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26917851415223393356780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5159727091150000000000 : Int) * 8 < (3 : Int) * 26917851415223393356781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39475737516470180070342 rfl
  have hBridge25 : q11EdgeS004G026082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G026082F02AtanIndex]
theorem q11EdgeS004G026082F02AtanRatio_exact : (q11EdgeS004G026082F02AtanReduced - (q11EdgeS004G026082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082F02AtanReduced * ((q11EdgeS004G026082F02AtanIndex : Rat) / 4)) = q11EdgeS004G026082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G026082F02AtanReduced = N3.frac (5159727091150000000000) (26917851415223393356781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G026082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G026082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107671405660893573427124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 4 - (1 : Int) * 26917851415223393356781) * (107671405660893573427124 : Int) = (-6278943050623393356781 : Int) * 26917851415223393356781 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082F02AtanReduced - ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6278943050623393356781) (107671405660893573427124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (26917851415223393356781 : Int) = (1289931772787500000000 : Int) * 26917851415223393356781 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082F02AtanReduced * ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1289931772787500000000) (26917851415223393356781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 26917851415223393356781 + (1289931772787500000000 : Int) * 1) * (26917851415223393356781 : Int) = (28207783188010893356781 : Int) * 1 * 26917851415223393356781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082F02AtanReduced * ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28207783188010893356781) (26917851415223393356781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (107671405660893573427124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (26917851415223393356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6637125456002563142772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28207783188010893356781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6278943050623393356781 : Int) * 26917851415223393356781 * (6637125456002563142772 : Int) = (-369349591213140785693 : Int) * 107671405660893573427124 * (28207783188010893356781 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082F02AtanReduced - ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F02AtanReduced * ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-369349591213140785693) (6637125456002563142772) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082F02AtanRatio = N3.frac (-369349591213140785693) (6637125456002563142772) := rfl
  have hInt35 : (6637125456002563142772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6637125456002563142772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-369349591213140785693 : Int) * 6637125456002563142772 = (-369349591213140785693 : Int) * 6637125456002563142772 := rfl
  have hBridge38 : ((q11EdgeS004G026082F02AtanReduced - ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F02AtanReduced * ((q11EdgeS004G026082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082F02AtanDown_exact : rdn q11EdgeS004G026082F02AtanRatio = q11EdgeS004G026082F02AtanDown := by
  have hBridge1 : q11EdgeS004G026082F02AtanRatio = N3.frac (-369349591213140785693) (6637125456002563142772) := rfl
  have hInt2 : 0 < (6637125456002563142772 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-61186755162 : Int) * 6637125456002563142772 ≤ (-369349591213140785693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2745822422469611780296 rfl
  have hInt4 : (-369349591213140785693 : Int) * 1099511627776 < ((-61186755162 : Int)+1) * 6637125456002563142772 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3891303033532951362475 rfl
  have hBridge5 : (rdn q11EdgeS004G026082F02AtanRatio) = N3.frac (-61186755162) 1099511627776 := root129_rdn_cert (-61186755162 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61186755162 : Int) * 549755813888 = (-30593377581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082F02AtanRatio) = q11EdgeS004G026082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082F02AtanUp_exact : rup q11EdgeS004G026082F02AtanRatio = q11EdgeS004G026082F02AtanUp := by
  have hBridge1 : q11EdgeS004G026082F02AtanRatio = N3.frac (-369349591213140785693) (6637125456002563142772) := rfl
  have hInt2 : 0 < (6637125456002563142772 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-61186755161 : Int)-1) * 6637125456002563142772 < (-369349591213140785693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2745822422469611780295 rfl
  have hInt4 : (-369349591213140785693 : Int) * 1099511627776 ≤ (-61186755161 : Int) * 6637125456002563142772 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3891303033532951362476 rfl
  have hBridge5 : (rup q11EdgeS004G026082F02AtanRatio) = N3.frac (-61186755161) 1099511627776 := root129_rup_cert (-61186755161 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F02AtanUp = N3.frac (-61186755161) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61186755161 : Int) * 1099511627776 = (-61186755161 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082F02AtanRatio) = q11EdgeS004G026082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082F02AtanH0 : Rat := ((969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G026082F02AtanH1 : Rat := ((3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G026082F02AtanH2 : Rat := ((2121047017685655334329000433149243264968637001849926055267568207156823413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G026082F02AtanH3 : Rat := ((1002368355254069387863727603900303570480086415991 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G026082F02AtanH4 : Rat := ((3316122411173907529737935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G026082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F02AtanP1 : Rat := ((935954751813633411561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G026082F02AtanP2 : Rat := ((876011297442520115907711881030391608456721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G026082F02AtanP3 : Rat := ((819906936483752912401029168796902565317809882143939045449551481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G026082F02AtanP4 : Rat := ((767395793246927450565634087390460856468987948256612108044485101868988635403330071841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G026082F02AtanP5 : Rat := ((718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G026082F02AtanP6 : Rat := ((672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G026082F02AtanH6_exact : hsum (-q11EdgeS004G026082F02AtanDown ^ 2) 6 0 = q11EdgeS004G026082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge8 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (-935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082F02AtanH5_exact : hsum (-q11EdgeS004G026082F02AtanDown ^ 2) 5 1 = q11EdgeS004G026082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge8 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (-935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-935954751813633411561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH6)) = q11EdgeS004G026082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F02AtanDown ^ 2) 5 0 q11EdgeS004G026082F02AtanH6 q11EdgeS004G026082F02AtanH5 q11EdgeS004G026082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f892e15b11a868a : q11EdgeS004G026082F02AtanH4 = N3.frac (3316122411173907529737935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanH4_exact : hsum (-q11EdgeS004G026082F02AtanDown ^ 2) 4 2 = q11EdgeS004G026082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge8 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (-935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F02AtanH4 = N3.frac (3316122411173907529737935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f892e15b11a868a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-935954751813633411561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-935954751813633411561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH5) = N3.frac (-935954751813633411561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-935954751813633411561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316122411173907529737935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH5)) = N3.frac (3316122411173907529737935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316122411173907529737935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316122411173907529737935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH5)) = q11EdgeS004G026082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F02AtanDown ^ 2) 4 1 q11EdgeS004G026082F02AtanH5 q11EdgeS004G026082F02AtanH4 q11EdgeS004G026082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2550fa2758d252d7 : q11EdgeS004G026082F02AtanH3 = N3.frac (1002368355254069387863727603900303570480086415991) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanH3_exact : hsum (-q11EdgeS004G026082F02AtanDown ^ 2) 3 3 = q11EdgeS004G026082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge8 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (-935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F02AtanH3 = N3.frac (1002368355254069387863727603900303570480086415991) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2550fa2758d252d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F02AtanH4 = N3.frac (3316122411173907529737935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f892e15b11a868a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-935954751813633411561 : Int) * (3316122411173907529737935 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-344860058703766914472245513163000790481029615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH4) = N3.frac (-344860058703766914472245513163000790481029615) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-344860058703766914472245513163000790481029615 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002368355254069387863727603900303570480086415991 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH4)) = N3.frac (1002368355254069387863727603900303570480086415991) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002368355254069387863727603900303570480086415991 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002368355254069387863727603900303570480086415991 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH4)) = q11EdgeS004G026082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F02AtanDown ^ 2) 3 2 q11EdgeS004G026082F02AtanH4 q11EdgeS004G026082F02AtanH3 q11EdgeS004G026082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5242375d23c50982 : q11EdgeS004G026082F02AtanH2 = N3.frac (2121047017685655334329000433149243264968637001849926055267568207156823413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanH2_exact : hsum (-q11EdgeS004G026082F02AtanDown ^ 2) 2 4 = q11EdgeS004G026082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge8 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (-935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F02AtanH2 = N3.frac (2121047017685655334329000433149243264968637001849926055267568207156823413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5242375d23c50982
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F02AtanH3 = N3.frac (1002368355254069387863727603900303570480086415991) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2550fa2758d252d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-935954751813633411561 : Int) * (1002368355254069387863727603900303570480086415991 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-938171425167662440180874486416114877260912315710600744497850754671951 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH3) = N3.frac (-938171425167662440180874486416114877260912315710600744497850754671951) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-938171425167662440180874486416114877260912315710600744497850754671951 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121047017685655334329000433149243264968637001849926055267568207156823413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH3)) = N3.frac (2121047017685655334329000433149243264968637001849926055267568207156823413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121047017685655334329000433149243264968637001849926055267568207156823413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121047017685655334329000433149243264968637001849926055267568207156823413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH3)) = q11EdgeS004G026082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F02AtanDown ^ 2) 2 3 q11EdgeS004G026082F02AtanH3 q11EdgeS004G026082F02AtanH2 q11EdgeS004G026082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c92eb42343b48934 : q11EdgeS004G026082F02AtanH1 = N3.frac (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanH1_exact : hsum (-q11EdgeS004G026082F02AtanDown ^ 2) 1 5 = q11EdgeS004G026082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge8 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (-935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F02AtanH1 = N3.frac (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c92eb42343b48934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F02AtanH2 = N3.frac (2121047017685655334329000433149243264968637001849926055267568207156823413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5242375d23c50982
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-935954751813633411561 : Int) * (2121047017685655334329000433149243264968637001849926055267568207156823413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1985204035023024855794585804849194787104413180617768483909743044187915630534651772658829677693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH2) = N3.frac (-1985204035023024855794585804849194787104413180617768483909743044187915630534651772658829677693) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1985204035023024855794585804849194787104413180617768483909743044187915630534651772658829677693 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH2)) = N3.frac (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH2)) = q11EdgeS004G026082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F02AtanDown ^ 2) 1 4 q11EdgeS004G026082F02AtanH2 q11EdgeS004G026082F02AtanH1 q11EdgeS004G026082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_470e1899b6f420be : q11EdgeS004G026082F02AtanH0 = N3.frac (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanH0_exact : hsum (-q11EdgeS004G026082F02AtanDown ^ 2) 0 6 = q11EdgeS004G026082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge8 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (-935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F02AtanH0 = N3.frac (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_470e1899b6f420be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F02AtanH1 = N3.frac (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c92eb42343b48934
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-935954751813633411561 : Int) * (3206368641135362104034504355379505400490410358533581524351438813881321387583187496864993837023881 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1000338655245621617195207669483436422781432475623651734413694152126669154307869196589523925036402016753870309686162747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH1) = N3.frac (-1000338655245621617195207669483436422781432475623651734413694152126669154307869196589523925036402016753870309686162747) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1000338655245621617195207669483436422781432475623651734413694152126669154307869196589523925036402016753870309686162747 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH1)) = N3.frac (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F02AtanDown ^ 2)) * q11EdgeS004G026082F02AtanH1)) = q11EdgeS004G026082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F02AtanDown ^ 2) 0 5 q11EdgeS004G026082F02AtanH1 q11EdgeS004G026082F02AtanH0 q11EdgeS004G026082F02AtanH1_exact hBridge33
theorem q11EdgeS004G026082F02AtanP0_exact : (q11EdgeS004G026082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c17bf6c012bdf1dd : q11EdgeS004G026082F02AtanP1 = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanP1_exact : (q11EdgeS004G026082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G026082F02AtanP1 = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c17bf6c012bdf1dd
  have hBridge2 : q11EdgeS004G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge10 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (935954751813633411561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02AtanP0 * (q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (935954751813633411561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (935954751813633411561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F02AtanP0 * (q11EdgeS004G026082F02AtanDown ^ 2)) = q11EdgeS004G026082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02AtanDown ^ 2) 0 q11EdgeS004G026082F02AtanP0 q11EdgeS004G026082F02AtanP1 q11EdgeS004G026082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57689c797a012242 : q11EdgeS004G026082F02AtanP2 = N3.frac (876011297442520115907711881030391608456721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanP2_exact : (q11EdgeS004G026082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G026082F02AtanP2 = N3.frac (876011297442520115907711881030391608456721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57689c797a012242
  have hBridge2 : q11EdgeS004G026082F02AtanP1 = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c17bf6c012bdf1dd
  have hBridge3 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge10 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (935954751813633411561 : Int) * (935954751813633411561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (876011297442520115907711881030391608456721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02AtanP1 * (q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (876011297442520115907711881030391608456721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (876011297442520115907711881030391608456721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (876011297442520115907711881030391608456721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F02AtanP1 * (q11EdgeS004G026082F02AtanDown ^ 2)) = q11EdgeS004G026082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02AtanDown ^ 2) 1 q11EdgeS004G026082F02AtanP1 q11EdgeS004G026082F02AtanP2 q11EdgeS004G026082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e3855e6504db75b : q11EdgeS004G026082F02AtanP3 = N3.frac (819906936483752912401029168796902565317809882143939045449551481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanP3_exact : (q11EdgeS004G026082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G026082F02AtanP3 = N3.frac (819906936483752912401029168796902565317809882143939045449551481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e3855e6504db75b
  have hBridge2 : q11EdgeS004G026082F02AtanP2 = N3.frac (876011297442520115907711881030391608456721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57689c797a012242
  have hBridge3 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge10 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (876011297442520115907711881030391608456721 : Int) * (935954751813633411561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (819906936483752912401029168796902565317809882143939045449551481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02AtanP2 * (q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (819906936483752912401029168796902565317809882143939045449551481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (819906936483752912401029168796902565317809882143939045449551481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (819906936483752912401029168796902565317809882143939045449551481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F02AtanP2 * (q11EdgeS004G026082F02AtanDown ^ 2)) = q11EdgeS004G026082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02AtanDown ^ 2) 2 q11EdgeS004G026082F02AtanP2 q11EdgeS004G026082F02AtanP3 q11EdgeS004G026082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70022f77fc61620c : q11EdgeS004G026082F02AtanP4 = N3.frac (767395793246927450565634087390460856468987948256612108044485101868988635403330071841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanP4_exact : (q11EdgeS004G026082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G026082F02AtanP4 = N3.frac (767395793246927450565634087390460856468987948256612108044485101868988635403330071841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70022f77fc61620c
  have hBridge2 : q11EdgeS004G026082F02AtanP3 = N3.frac (819906936483752912401029168796902565317809882143939045449551481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e3855e6504db75b
  have hBridge3 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge10 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (819906936483752912401029168796902565317809882143939045449551481 : Int) * (935954751813633411561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (767395793246927450565634087390460856468987948256612108044485101868988635403330071841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02AtanP3 * (q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (767395793246927450565634087390460856468987948256612108044485101868988635403330071841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (767395793246927450565634087390460856468987948256612108044485101868988635403330071841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (767395793246927450565634087390460856468987948256612108044485101868988635403330071841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F02AtanP3 * (q11EdgeS004G026082F02AtanDown ^ 2)) = q11EdgeS004G026082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02AtanDown ^ 2) 3 q11EdgeS004G026082F02AtanP3 q11EdgeS004G026082F02AtanP4 q11EdgeS004G026082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b4720b1578667b0 : q11EdgeS004G026082F02AtanP5 = N3.frac (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanP5_exact : (q11EdgeS004G026082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G026082F02AtanP5 = N3.frac (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b4720b1578667b0
  have hBridge2 : q11EdgeS004G026082F02AtanP4 = N3.frac (767395793246927450565634087390460856468987948256612108044485101868988635403330071841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70022f77fc61620c
  have hBridge3 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge10 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (767395793246927450565634087390460856468987948256612108044485101868988635403330071841 : Int) * (935954751813633411561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02AtanP4 * (q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F02AtanP4 * (q11EdgeS004G026082F02AtanDown ^ 2)) = q11EdgeS004G026082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02AtanDown ^ 2) 4 q11EdgeS004G026082F02AtanP4 q11EdgeS004G026082F02AtanP5 q11EdgeS004G026082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d23daa313c053a6a : q11EdgeS004G026082F02AtanP6 = N3.frac (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanP6_exact : (q11EdgeS004G026082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G026082F02AtanP6 = N3.frac (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d23daa313c053a6a
  have hBridge2 : q11EdgeS004G026082F02AtanP5 = N3.frac (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b4720b1578667b0
  have hBridge3 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30593377581 : Int) * (-30593377581 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (935954751813633411561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F02AtanDown ^ 2) = (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanDown) := pow_two q11EdgeS004G026082F02AtanDown
  have hBridge10 : (q11EdgeS004G026082F02AtanDown ^ 2) = N3.frac (935954751813633411561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (718247739211254320786280248305428072360371832869410890225382202187093238656057422652704698163136049953801 : Int) * (935954751813633411561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F02AtanP5 * (q11EdgeS004G026082F02AtanDown ^ 2)) = N3.frac (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F02AtanP5 * (q11EdgeS004G026082F02AtanDown ^ 2)) = q11EdgeS004G026082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F02AtanDown ^ 2) 5 q11EdgeS004G026082F02AtanP5 q11EdgeS004G026082F02AtanP6 q11EdgeS004G026082F02AtanP5_exact hBridge19
def q11EdgeS004G026082F02AtanSeries : QI := ⟨((-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497 : Rat) / (385 * 2 ^ 507)), ((-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS004G026082F02AtanShifted : QI := ⟨((2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791 : Rat) / (36716461181640625 * 2 ^ 507)), ((2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G026082F02AtanPositive : QI := ⟨((21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743 : Rat) / (36716461181640625 * 2 ^ 507)), ((21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G026082F02AtanValue : QI := ⟨((1518875648431 : Rat) / 1099511627776), ((1518875648433 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aff54f6293182bbe : q11EdgeS004G026082F02AtanSeries.lo = N3.frac (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a60d1576d911029d : q11EdgeS004G026082F02AtanSeries.hi = N3.frac (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanSeries_exact : atser q11EdgeS004G026082F02AtanRatio = q11EdgeS004G026082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082F02AtanRatio q11EdgeS004G026082F02AtanDown q11EdgeS004G026082F02AtanUp q11EdgeS004G026082F02AtanH0 q11EdgeS004G026082F02AtanP6 q11EdgeS004G026082F02AtanSeries
    q11EdgeS004G026082F02AtanDown_exact q11EdgeS004G026082F02AtanUp_exact q11EdgeS004G026082F02AtanH0_exact q11EdgeS004G026082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F02AtanDown = N3.frac (-30593377581) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G026082F02AtanUp = N3.frac (-61186755161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F02AtanH0 = N3.frac (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_470e1899b6f420be
  have hBridge7 : q11EdgeS004G026082F02AtanP6 = N3.frac (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d23daa313c053a6a
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30593377581 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30593377580 rfl
  have hBridge11 : q11EdgeS004G026082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-30593377581 : Int) * (969865094023914346173360340398055207734383343148644954163832255328487915295383400268657996595327919372721443371473783493 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-29671449024105678236084355377368390808301381173143584491244558321211229978427209510578710929995879497880791788598807102843994070433 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanH0) = N3.frac (-29671449024105678236084355377368390808301381173143584491244558321211229978427209510578710929995879497880791788598807102843994070433) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082F02AtanDown) = N3.frac (30593377581) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30593377581) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30593377581 : Int) * (672247384494172832609625338326268177806237432729772389477615231342216296960729547030338348736645165063998530909047824069293361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20566318061669914162298577550360392934291066036438014251477274119889088598291221761522238365084239866020977085729799250938351700929539741 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082F02AtanDown) * q11EdgeS004G026082F02AtanP6) = N3.frac (20566318061669914162298577550360392934291066036438014251477274119889088598291221761522238365084239866020977085729799250938351700929539741) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20566318061669914162298577550360392934291066036438014251477274119889088598291221761522238365084239866020977085729799250938351700929539741 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1582024466282301089407582888489260994945466618187539557805944163068391430637786289347864489621864605078536698902292250072180900071503057 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082F02AtanDown) * q11EdgeS004G026082F02AtanP6) / (13 : Rat)) = N3.frac (1582024466282301089407582888489260994945466618187539557805944163068391430637786289347864489621864605078536698902292250072180900071503057) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-29671449024105678236084355377368390808301381173143584491244558321211229978427209510578710929995879497880791788598807102843994070433 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (1582024466282301089407582888489260994945466618187539557805944163068391430637786289347864489621864605078536698902292250072180900071503057 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanH0) - (((-q11EdgeS004G026082F02AtanDown) * q11EdgeS004G026082F02AtanP6) / (13 : Rat))) = N3.frac (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-29671449024105678236084355377368390808301381173143584491244558321211229978427209510578710929995879497880791788598807102843994070433 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (1582024466282301089407582888489260994945466618187539557805944163068391430637786289347864489621864605078536698902292250072180900071503057 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-8967645207655160898453380222982403502229917259823956867651590614882832321790864410585642308669096289280025492153892981517527475102795357374376714727346607 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanH0) + (((-q11EdgeS004G026082F02AtanDown) * q11EdgeS004G026082F02AtanP6) / (13 : Rat))) = N3.frac (-8967645207655160898453380222982403502229917259823956867651590614882832321790864410585642308669096289280025492153892981517527475102795357374376714727346607) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-61186755161 : Int) * 549755813888 - (-30593377581 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G026082F02AtanUp - q11EdgeS004G026082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-8967645207655160898453380222982403502229917259823956867651590614882832321790864410585642308669096289280025492153892981517527475102795357374376714727346607 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanH0) + (((-q11EdgeS004G026082F02AtanDown) * q11EdgeS004G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F02AtanUp - q11EdgeS004G026082F02AtanDown)) = N3.frac (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082F02AtanSeries.lo = N3.frac (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aff54f6293182bbe
  have hBridge53 : q11EdgeS004G026082F02AtanSeries.hi = N3.frac (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a60d1576d911029d
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanH0) - (((-q11EdgeS004G026082F02AtanDown) * q11EdgeS004G026082F02AtanP6) / (13 : Rat))) = q11EdgeS004G026082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082F02AtanDown * q11EdgeS004G026082F02AtanH0) + (((-q11EdgeS004G026082F02AtanDown) * q11EdgeS004G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F02AtanUp - q11EdgeS004G026082F02AtanDown)) = q11EdgeS004G026082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c3a0e7a2924c786b : q11EdgeS004G026082F02AtanShifted.lo = N3.frac (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2036e4e78b93cca5 : q11EdgeS004G026082F02AtanShifted.hi = N3.frac (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanShifted_exact : atanS q11EdgeS004G026082F02AtanReduced = q11EdgeS004G026082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082F02AtanReduced q11EdgeS004G026082F02AtanRatio q11EdgeS004G026082F02AtanIndex q11EdgeS004G026082F02AtanSeries q11EdgeS004G026082F02AtanShifted
    q11EdgeS004G026082F02AtanIndex_exact q11EdgeS004G026082F02AtanRatio_exact q11EdgeS004G026082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082F02AtanSeries.lo = N3.frac (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aff54f6293182bbe
  have hBridge9 : q11EdgeS004G026082F02AtanSeries.hi = N3.frac (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a60d1576d911029d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-8967645207655162116612219260354242346068741396554922975660886619288291832367869973247043899764539087135682500989638891990785629867827912953669769784700497 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G026082F02AtanSeries.lo) = N3.frac (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-8967645207508447862336234591990958808202772603120684127792458059575120477374877091317379398055532098645327688333515373060283633572674816525191413232849327 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G026082F02AtanSeries.hi) = N3.frac (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082F02AtanShifted.lo = N3.frac (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a0e7a2924c786b
  have hBridge21 : q11EdgeS004G026082F02AtanShifted.hi = N3.frac (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2036e4e78b93cca5
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G026082F02AtanSeries.lo) = q11EdgeS004G026082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G026082F02AtanSeries.hi) = q11EdgeS004G026082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e5b5c932f5117a61 : q11EdgeS004G026082F02AtanPositive.lo = N3.frac (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54ac8702d06e4639 : q11EdgeS004G026082F02AtanPositive.hi = N3.frac (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F02AtanPositive_exact : atanP q11EdgeS004G026082F02AtanMagnitude = q11EdgeS004G026082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082F02AtanMagnitude q11EdgeS004G026082F02AtanReduced q11EdgeS004G026082F02AtanShifted q11EdgeS004G026082F02AtanPositive
    q11EdgeS004G026082F02AtanReduced_exact q11EdgeS004G026082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F02AtanMagnitude = N3.frac (26917851415223393356781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (26917851415223393356781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21758124324073393356780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082F02AtanShifted.lo = N3.frac (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a0e7a2924c786b
  have hBridge24 : q11EdgeS004G026082F02AtanShifted.hi = N3.frac (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2036e4e78b93cca5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2913524792442575738672025117609044126902016531821587781723796317773828683601247624186165476054501854809573564020831205440685555949847266882396556878014237445461653197697 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F02AtanShifted.hi) = N3.frac (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2913524792428583977025886921934383703568422326923367049958917014817135432883658619748793320990619817396963518305903090296023329474821573272477313126773160562208931441791 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F02AtanShifted.lo) = N3.frac (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082F02AtanPositive.lo = N3.frac (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5b5c932f5117a61
  have hBridge46 : q11EdgeS004G026082F02AtanPositive.hi = N3.frac (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54ac8702d06e4639
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F02AtanShifted.hi) = q11EdgeS004G026082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F02AtanShifted.lo) = q11EdgeS004G026082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082F02AtanValue_exact : atanI q11EdgeS004G026082F02AtanArgument = q11EdgeS004G026082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082F02AtanArgument q11EdgeS004G026082F02AtanMagnitude q11EdgeS004G026082F02AtanPositive q11EdgeS004G026082F02AtanValue
    q11EdgeS004G026082F02AtanMagnitude_exact q11EdgeS004G026082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F02AtanArgument = N3.frac (26917851415223393356781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (26917851415223393356781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26917851415223393356781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F02AtanPositive.lo = N3.frac (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5b5c932f5117a61
  have hBridge10 : q11EdgeS004G026082F02AtanPositive.hi = N3.frac (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54ac8702d06e4639
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1518875648431 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10593530635332795418157701462987285532252996664987366687050338558406195981862641805939756547742274877090738619426474563689422068722250569314325522814828649248127417581568 rfl
  have hInt13 : (21251569544392711689935589386290318245528698460011101352023305635635602608742232832678782970313736651265434809791699149805029687877497417328073290689150459552531927919743 : Int) * 1099511627776 < ((1518875648431 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4790446220624414298090809685433438022476094982065611144383586938627635947041163170013111928154613556784888497139817273939345555425282100675072464513171350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS004G026082F02AtanPositive.lo) = N3.frac (1518875648431) 1099511627776 := root129_rdn_cert (1518875648431 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1518875648433 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10593658486949105705211786578708996314489818643646143455467981435921320213219074111632030855181523928914617165715595631659561608057810068315429451358105489213279923339263 rfl
  have hInt17 : (21251569544406703451658647466244764717443535220651425701561830396827560748616991464601324285022137713557809197886111707119070049935354570126136372561129199785731639612289 : Int) * 1099511627776 ≤ (1518875648433 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4790318369008104011036724569711727240239273003406834375965944061112511715684730864320837620715364504961009950850696205969206016089722601673968535969894510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS004G026082F02AtanPositive.hi) = N3.frac (1518875648433) 1099511627776 := root129_rup_cert (1518875648433 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082F02AtanValue.lo = N3.frac (1518875648431) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G026082F02AtanValue.hi = N3.frac (1518875648433) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1518875648431 : Int) * 1099511627776 = (1518875648431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082F02AtanPositive.lo) = q11EdgeS004G026082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1518875648433 : Int) * 1099511627776 = (1518875648433 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082F02AtanPositive.hi) = q11EdgeS004G026082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082F02 : EV := ⟨⟨((3844189407943 : Rat) / 1099511627776), ((3844189407977 : Rat) / 1099511627776)⟩, ⟨((3334859189589 : Rat) / 2199023255552), ((3334859189603 : Rat) / 2199023255552)⟩, ⟨((1518875648431 : Rat) / 1099511627776), ((1518875648433 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082F02AtU_exact : edge q11EdgeS004G026082F02U q11EdgeS004G026082Y = q11EdgeS004G026082F02 := by
  refine q11Edge082_exact q11EdgeS004G026082F02U q11EdgeS004G026082Y q11EdgeS004G026082F02LogArgument q11EdgeS004G026082F02AtanArgument q11EdgeS004G026082F02LogValue q11EdgeS004G026082F02AtanValue q11EdgeS004G026082F02
    q11EdgeS004G026082F02LogArgument_exact q11EdgeS004G026082F02AtanArgument_exact q11EdgeS004G026082F02LogValue_exact q11EdgeS004G026082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F02U = N3.frac (26917851415223393356781) (6015342333485144845000) := rfl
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
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (26917851415223393356781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26917851415223393356781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082F02LogValue.lo = N3.frac (3334859189589) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G026082F02LogValue.hi = N3.frac (3334859189603) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3334859189589 : Int) * (2199023255552 : Int) = (3334859189589 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.lo) = N3.frac (3334859189589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3334859189603 : Int) * (2199023255552 : Int) = (3334859189603 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.hi) = N3.frac (3334859189603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082F02AtanValue.lo = N3.frac (1518875648431) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082F02AtanValue.hi = N3.frac (1518875648433) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3334859189589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1135835934037 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.lo) - (1 : Rat)) = N3.frac (1135835934037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26917851415223393356781 : Int) * (1135835934037 : Int) * (13227877681440267679282170429440000 : Int) = (30574262904479445314412007922654897 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.lo) - (1 : Rat))) = N3.frac (30574262904479445314412007922654897) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (1518875648431 : Int) * (10334279438625209124439195648 : Int) = (12245287236402271392946328125 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.lo) = N3.frac (12245287236402271392946328125) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30574262904479445314412007922654897 : Int) * 10334279438625209124439195648 + (12245287236402271392946328125 : Int) * 13227877681440267679282170429440000) * (13227877681440267679282170429440000 : Int) = (46248230567074352697383307922654897 : Int) * 13227877681440267679282170429440000 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.lo)) = N3.frac (46248230567074352697383307922654897) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3334859189603 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1135835934051 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.hi) - (1 : Rat)) = N3.frac (1135835934051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26917851415223393356781 : Int) * (1135835934051 : Int) * (13227877681440267679282170429440000 : Int) = (30574262904856295234225135429649831 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.hi) - (1 : Rat))) = N3.frac (30574262904856295234225135429649831) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (1518875648433 : Int) * (10334279438625209124439195648 : Int) = (12245287236418395540106171875 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.hi) = N3.frac (12245287236418395540106171875) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((30574262904856295234225135429649831 : Int) * 10334279438625209124439195648 + (12245287236418395540106171875 : Int) * 13227877681440267679282170429440000) * (13227877681440267679282170429440000 : Int) = (46248230567471841525561035429649831 : Int) * 13227877681440267679282170429440000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.hi)) = N3.frac (46248230567471841525561035429649831) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13227877681440267679282170429440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3844189407943 : Int) * 13227877681440267679282170429440000 ≤ (46248230567074352697383307922654897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5394914782291879464747250925699072 rfl
  have hInt80 : (46248230567074352697383307922654897 : Int) * 1099511627776 < ((3844189407943 : Int)+1) * 13227877681440267679282170429440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7832962899148388214534919503740927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.lo))) = N3.frac (3844189407943) 1099511627776 := root129_rdn_cert (3844189407943 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13227877681440267679282170429440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3844189407977 : Int)-1) * 13227877681440267679282170429440000 < (46248230567471841525561035429649831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5918539787230993093005935279865855 rfl
  have hInt84 : (46248230567471841525561035429649831 : Int) * 1099511627776 ≤ (3844189407977 : Int) * 13227877681440267679282170429440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7309337894209274586276235149574144 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.hi))) = N3.frac (3844189407977) 1099511627776 := root129_rup_cert (3844189407977 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082F02.g.lo = N3.frac (3844189407943) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3844189407943 : Int) * 1099511627776 = (3844189407943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.lo))) = q11EdgeS004G026082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082F02.g.hi = N3.frac (3844189407977) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3844189407977 : Int) * 1099511627776 = (3844189407977 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F02AtanValue.hi))) = q11EdgeS004G026082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082F02.l.lo = N3.frac (3334859189589) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3334859189589 : Int) * 2199023255552 = (3334859189589 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.lo) = q11EdgeS004G026082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082F02.l.hi = N3.frac (3334859189603) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3334859189603 : Int) * 2199023255552 = (3334859189603 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F02LogValue.hi) = q11EdgeS004G026082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082F02.a.lo = N3.frac (1518875648431) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1518875648431 : Int) * 1099511627776 = (1518875648431 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082F02AtanValue.lo = q11EdgeS004G026082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082F02.a.hi = N3.frac (1518875648433) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1518875648433 : Int) * 1099511627776 = (1518875648433 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082F02AtanValue.hi = q11EdgeS004G026082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082F02_exact : edge (q11EdgeS004G026082X + frequencyEdge 2) q11EdgeS004G026082Y = q11EdgeS004G026082F02 := by
  rw [q11EdgeS004G026082F02U_exact]
  exact q11EdgeS004G026082F02AtU_exact

end Li2Lean.P0.Q11Data
end
