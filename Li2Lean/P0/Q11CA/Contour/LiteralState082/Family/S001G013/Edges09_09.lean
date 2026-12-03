/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082F00U : Rat := ((227108566470379049109 : Rat) / 78256693740363205000)
def q11EdgeS001G013082F00LogArgument : Rat := ((51632255272342975996410147728687033693881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082F00AtanArgument : Rat := ((227108566470379049109 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082F00U_exact : q11EdgeS001G013082X + frequencyEdge 0 = q11EdgeS001G013082F00U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 2 + (1 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (227108566470379049109 : Int) * 78256693740363205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G013082X + frequencyEdge 0) = N3.frac (227108566470379049109) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082F00U = N3.frac (227108566470379049109) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227108566470379049109 : Int) * 78256693740363205000 = (227108566470379049109 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X + frequencyEdge 0) = q11EdgeS001G013082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082F00LogArgument_exact : q11EdgeS001G013082F00U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082F00LogArgument := by
  have hBridge1 : q11EdgeS001G013082F00U = N3.frac (227108566470379049109) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227108566470379049109 : Int) * (227108566470379049109 : Int) * (6124110115173001632499805317872025000000 : Int) = (51578300964230578860433585228687033693881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082F00U * q11EdgeS001G013082F00U) = N3.frac (51578300964230578860433585228687033693881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00U ^ 2) = (q11EdgeS001G013082F00U * q11EdgeS001G013082F00U) := pow_two q11EdgeS001G013082F00U
  have hBridge8 : (q11EdgeS001G013082F00U ^ 2) = N3.frac (51578300964230578860433585228687033693881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51578300964230578860433585228687033693881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (51632255272342975996410147728687033693881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082F00U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (51632255272342975996410147728687033693881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082F00LogArgument = N3.frac (51632255272342975996410147728687033693881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51632255272342975996410147728687033693881 : Int) * 6124110115173001632499805317872025000000 = (51632255272342975996410147728687033693881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082F00U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082F00AtanArgument_exact : q11EdgeS001G013082F00U / q11EdgeS001G013082Y = q11EdgeS001G013082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G013082F00U = N3.frac (227108566470379049109) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227108566470379049109 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (227108566470379049109 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082F00U / q11EdgeS001G013082Y) = N3.frac (227108566470379049109) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082F00AtanArgument = N3.frac (227108566470379049109) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227108566470379049109 : Int) * 7345359631250000000 = (227108566470379049109 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082F00U / q11EdgeS001G013082Y) = q11EdgeS001G013082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082F00LogK : Int := 3
def q11EdgeS001G013082F00LogDown : Rat := ((1158745188537 : Rat) / 1099511627776)
def q11EdgeS001G013082F00LogUp : Rat := ((579372594269 : Rat) / 549755813888)
def q11EdgeS001G013082F00LogY : Rat := ((59233560761 : Rat) / 2258256816313)
theorem q11EdgeS001G013082F00LogK_exact : logRed q11EdgeS001G013082F00LogArgument = q11EdgeS001G013082F00LogK := by
  have hBridge1 : q11EdgeS001G013082F00LogArgument = N3.frac (51632255272342975996410147728687033693881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-538831122368507523213237820412676751479 : Int) * 51632255272342975996410147728687033693881 + (4542874888856881872261189042120080320192 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082F00LogArgument.num = (51632255272342975996410147728687033693881 : Int) ∧ q11EdgeS001G013082F00LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-538831122368507523213237820412676751479) (4542874888856881872261189042120080320192) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51632255272342975996410147728687033693881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51632255272342975996410147728687033693881 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51632255272342975996410147728687033693881 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48992880921384013059998442542976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51632255272342975996410147728687033693881 : Int) * 1 * (48992880921384013059998442542976200000000 : Int) = (51632255272342975996410147728687033693881 : Int) * 6124110115173001632499805317872025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082F00LogArgument / pow2z (3 : Int)) = N3.frac (51632255272342975996410147728687033693881) (48992880921384013059998442542976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48992880921384013059998442542976200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48992880921384013059998442542976199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51632255272342975996410147728687033693881 : Int) * 3 ≤ (4 : Int) * 48992880921384013059998442542976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41074757868507124250763326985843698918357 rfl
  have hBridge42 : (q11EdgeS001G013082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48992880921384013059998442542976200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48992880921384013059998442542976199999999 rfl
  have hInt45 : (2 : Int) * 48992880921384013059998442542976200000000 ≤ (51632255272342975996410147728687033693881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56911003974260901869233558100108701081643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G013082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51632255272342975996410147728687033693881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G013082F00LogDown_exact : rdn (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK) = q11EdgeS001G013082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogArgument = N3.frac (51632255272342975996410147728687033693881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48992880921384013059998442542976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51632255272342975996410147728687033693881 : Int) * 1 * (48992880921384013059998442542976200000000 : Int) = (51632255272342975996410147728687033693881 : Int) * 6124110115173001632499805317872025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK) = N3.frac (51632255272342975996410147728687033693881) (48992880921384013059998442542976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48992880921384013059998442542976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158745188537 : Int) * 48992880921384013059998442542976200000000 ≤ (51632255272342975996410147728687033693881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19875242987451464305991033920237000838656 rfl
  have hInt18 : (51632255272342975996410147728687033693881 : Int) * 1099511627776 < ((1158745188537 : Int)+1) * 48992880921384013059998442542976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29117637933932548754007408622739199161343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK)) = N3.frac (1158745188537) 1099511627776 := root129_rdn_cert (1158745188537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F00LogDown = N3.frac (1158745188537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158745188537 : Int) * 1099511627776 = (1158745188537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK)) = q11EdgeS001G013082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F00LogUp_exact : rup (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK) = q11EdgeS001G013082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogArgument = N3.frac (51632255272342975996410147728687033693881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48992880921384013059998442542976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51632255272342975996410147728687033693881 : Int) * 1 * (48992880921384013059998442542976200000000 : Int) = (51632255272342975996410147728687033693881 : Int) * 6124110115173001632499805317872025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK) = N3.frac (51632255272342975996410147728687033693881) (48992880921384013059998442542976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48992880921384013059998442542976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158745188538 : Int)-1) * 48992880921384013059998442542976200000000 < (51632255272342975996410147728687033693881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19875242987451464305991033920237000838655 rfl
  have hInt18 : (51632255272342975996410147728687033693881 : Int) * 1099511627776 ≤ (1158745188538 : Int) * 48992880921384013059998442542976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29117637933932548754007408622739199161344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK)) = N3.frac (1158745188538) 1099511627776 := root129_rup_cert (1158745188538 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F00LogUp = N3.frac (579372594269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158745188538 : Int) * 549755813888 = (579372594269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082F00LogArgument / pow2z q11EdgeS001G013082F00LogK)) = q11EdgeS001G013082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F00LogY_exact : logCoordinate q11EdgeS001G013082F00LogDown = q11EdgeS001G013082F00LogY := by
  have hBridge1 : q11EdgeS001G013082F00LogDown = N3.frac (1158745188537) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158745188537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59233560761 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082F00LogDown - (1 : Rat)) = N3.frac (59233560761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158745188537 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258256816313 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082F00LogDown + (1 : Rat)) = N3.frac (2258256816313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59233560761 : Int) * 1099511627776 * (2258256816313 : Int) = (59233560761 : Int) * 1099511627776 * (2258256816313 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082F00LogDown - (1 : Rat)) / (q11EdgeS001G013082F00LogDown + (1 : Rat))) = N3.frac (59233560761) (2258256816313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082F00LogDown = ((q11EdgeS001G013082F00LogDown - (1 : Rat)) / (q11EdgeS001G013082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082F00LogDown = N3.frac (59233560761) (2258256816313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt23 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59233560761 : Int) * 2258256816313 = (59233560761 : Int) * 2258256816313 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082F00LogDown = q11EdgeS001G013082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082F00LogH0 : Rat := ((11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132 : Rat) / 11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785)
def q11EdgeS001G013082F00LogH1 : Rat := ((781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507 : Rat) / 2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265)
def q11EdgeS001G013082F00LogH2 : Rat := ((91957403501011524204571843844322177021868770741056584323757507995845513641312 : Rat) / 459561054850428907076316494789509892263970367605939074020558056054484456604185)
def q11EdgeS001G013082F00LogH3 : Rat := ((2576089683636841241886025593285198190927378495575695 : Rat) / 18022978047818748596872913543662173613422537305741973)
def q11EdgeS001G013082F00LogH4 : Rat := ((56128539865149236562145748 : Rat) / 504872660993988535668482931)
def q11EdgeS001G013082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F00LogP1 : Rat := ((3508614720427078899121 : Rat) / 5099723848424126622913969)
def q11EdgeS001G013082F00LogP2 : Rat := ((12310377256397589024297067708314405294572641 : Rat) / 26007183330185784411072025315529832054000775332961)
def q11EdgeS001G013082F00LogP3 : Rat := ((43192370855807297389585608089003973002318818873627417234445548561 : Rat) / 132629453059286841869066809463062017969399817490891507653840708818033032209)
def q11EdgeS001G013082F00LogP4 : Rat := ((151545388194831031300041784440092888367455571408248502249167137292008965160250825714881 : Rat) / 676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521)
def q11EdgeS001G013082F00LogP5 : Rat := ((531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601 : Rat) / 3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849)
def q11EdgeS001G013082F00LogP6 : Rat := ((1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721 : Rat) / 17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681)
theorem q11EdgeS001G013082F00LogH6_exact : hsum (q11EdgeS001G013082F00LogY ^ 2) 6 0 = q11EdgeS001G013082F00LogH6 := by
  have hBridge1 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt2 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge6 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge8 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082F00LogH5_exact : hsum (q11EdgeS001G013082F00LogY ^ 2) 5 1 = q11EdgeS001G013082F00LogH5 := by
  have hBridge1 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt2 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge6 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge8 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3508614720427078899121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5099723848424126622913969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH6)) = q11EdgeS001G013082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 5 0 q11EdgeS001G013082F00LogH6 q11EdgeS001G013082F00LogH5 q11EdgeS001G013082F00LogH6_exact hBridge32
theorem q11EdgeS001G013082F00LogH4_exact : hsum (q11EdgeS001G013082F00LogY ^ 2) 4 2 = q11EdgeS001G013082F00LogH4 := by
  have hBridge1 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt2 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge6 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge8 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogH4 = N3.frac (56128539865149236562145748) (504872660993988535668482931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56096962332665392852053659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3508614720427078899121 : Int) * (1 : Int) * (56096962332665392852053659 : Int) = (3508614720427078899121 : Int) * 5099723848424126622913969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH5) = N3.frac (3508614720427078899121) (56096962332665392852053659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56096962332665392852053659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504872660993988535668482931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56096962332665392852053659 + (3508614720427078899121 : Int) * 9) * (504872660993988535668482931 : Int) = (56128539865149236562145748 : Int) * 9 * 56096962332665392852053659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH5)) = N3.frac (56128539865149236562145748) (504872660993988535668482931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504872660993988535668482931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504872660993988535668482931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56128539865149236562145748 : Int) * 504872660993988535668482931 = (56128539865149236562145748 : Int) * 504872660993988535668482931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH5)) = q11EdgeS001G013082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 4 1 q11EdgeS001G013082F00LogH5 q11EdgeS001G013082F00LogH4 q11EdgeS001G013082F00LogH5_exact hBridge32
theorem q11EdgeS001G013082F00LogH3_exact : hsum (q11EdgeS001G013082F00LogY ^ 2) 3 3 = q11EdgeS001G013082F00LogH3 := by
  have hBridge1 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt2 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge6 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge8 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogH3 = N3.frac (2576089683636841241886025593285198190927378495575695) (18022978047818748596872913543662173613422537305741973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F00LogH4 = N3.frac (56128539865149236562145748) (504872660993988535668482931) := rfl
  have hInt19 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504872660993988535668482931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2574711149688392656696130506237453373346076757963139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3508614720427078899121 : Int) * (56128539865149236562145748 : Int) * (2574711149688392656696130506237453373346076757963139 : Int) = (196933421206940741413583863963545368757391087508 : Int) * 5099723848424126622913969 * 504872660993988535668482931 := rfl
  have hBridge23 : ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH4) = N3.frac (196933421206940741413583863963545368757391087508) (2574711149688392656696130506237453373346076757963139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2574711149688392656696130506237453373346076757963139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18022978047818748596872913543662173613422537305741973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2574711149688392656696130506237453373346076757963139 + (196933421206940741413583863963545368757391087508 : Int) * 7) * (18022978047818748596872913543662173613422537305741973 : Int) = (2576089683636841241886025593285198190927378495575695 : Int) * 7 * 2574711149688392656696130506237453373346076757963139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH4)) = N3.frac (2576089683636841241886025593285198190927378495575695) (18022978047818748596872913543662173613422537305741973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18022978047818748596872913543662173613422537305741973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18022978047818748596872913543662173613422537305741973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2576089683636841241886025593285198190927378495575695 : Int) * 18022978047818748596872913543662173613422537305741973 = (2576089683636841241886025593285198190927378495575695 : Int) * 18022978047818748596872913543662173613422537305741973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH4)) = q11EdgeS001G013082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 3 2 q11EdgeS001G013082F00LogH4 q11EdgeS001G013082F00LogH3 q11EdgeS001G013082F00LogH4_exact hBridge32
theorem q11EdgeS001G013082F00LogH2_exact : hsum (q11EdgeS001G013082F00LogY ^ 2) 2 4 = q11EdgeS001G013082F00LogH2 := by
  have hBridge1 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt2 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge6 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge8 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogH2 = N3.frac (91957403501011524204571843844322177021868770741056584323757507995845513641312) (459561054850428907076316494789509892263970367605939074020558056054484456604185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F00LogH3 = N3.frac (2576089683636841241886025593285198190927378495575695) (18022978047818748596872913543662173613422537305741973) := rfl
  have hInt19 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18022978047818748596872913543662173613422537305741973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91912210970085781415263298957901978452794073521187814804111611210896891320837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3508614720427078899121 : Int) * (2576089683636841241886025593285198190927378495575695 : Int) * (91912210970085781415263298957901978452794073521187814804111611210896891320837 : Int) = (9038506185148557861708977284039713814939443973753903929179356989724464095 : Int) * 5099723848424126622913969 * 18022978047818748596872913543662173613422537305741973 := rfl
  have hBridge23 : ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH3) = N3.frac (9038506185148557861708977284039713814939443973753903929179356989724464095) (91912210970085781415263298957901978452794073521187814804111611210896891320837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91912210970085781415263298957901978452794073521187814804111611210896891320837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (459561054850428907076316494789509892263970367605939074020558056054484456604185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91912210970085781415263298957901978452794073521187814804111611210896891320837 + (9038506185148557861708977284039713814939443973753903929179356989724464095 : Int) * 5) * (459561054850428907076316494789509892263970367605939074020558056054484456604185 : Int) = (91957403501011524204571843844322177021868770741056584323757507995845513641312 : Int) * 5 * 91912210970085781415263298957901978452794073521187814804111611210896891320837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH3)) = N3.frac (91957403501011524204571843844322177021868770741056584323757507995845513641312) (459561054850428907076316494789509892263970367605939074020558056054484456604185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (459561054850428907076316494789509892263970367605939074020558056054484456604185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (459561054850428907076316494789509892263970367605939074020558056054484456604185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91957403501011524204571843844322177021868770741056584323757507995845513641312 : Int) * 459561054850428907076316494789509892263970367605939074020558056054484456604185 = (91957403501011524204571843844322177021868770741056584323757507995845513641312 : Int) * 459561054850428907076316494789509892263970367605939074020558056054484456604185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH3)) = q11EdgeS001G013082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 2 3 q11EdgeS001G013082F00LogH3 q11EdgeS001G013082F00LogH2 q11EdgeS001G013082F00LogH3_exact hBridge32
theorem q11EdgeS001G013082F00LogH1_exact : hsum (q11EdgeS001G013082F00LogY ^ 2) 1 5 = q11EdgeS001G013082F00LogH1 := by
  have hBridge1 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt2 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge6 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge8 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogH1 = N3.frac (781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507) (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F00LogH2 = N3.frac (91957403501011524204571843844322177021868770741056584323757507995845513641312) (459561054850428907076316494789509892263970367605939074020558056054484456604185) := rfl
  have hInt19 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (459561054850428907076316494789509892263970367605939074020558056054484456604185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3508614720427078899121 : Int) * (91957403501011524204571843844322177021868770741056584323757507995845513641312 : Int) * (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) = (322643099575901635367034655576952966985560766799322237061476819654100130768892140320158317026086752 : Int) * 5099723848424126622913969 * 459561054850428907076316494789509892263970367605939074020558056054484456604185 := rfl
  have hBridge23 : ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH2) = N3.frac (322643099575901635367034655576952966985560766799322237061476819654100130768892140320158317026086752) (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 + (322643099575901635367034655576952966985560766799322237061476819654100130768892140320158317026086752 : Int) * 3) * (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) = (781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507 : Int) * 3 * 2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH2)) = N3.frac (781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507) (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507 : Int) * 2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 = (781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507 : Int) * 2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH2)) = q11EdgeS001G013082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 1 4 q11EdgeS001G013082F00LogH2 q11EdgeS001G013082F00LogH1 q11EdgeS001G013082F00LogH2_exact hBridge32
theorem q11EdgeS001G013082F00LogH0_exact : hsum (q11EdgeS001G013082F00LogY ^ 2) 0 6 = q11EdgeS001G013082F00LogH0 := by
  have hBridge1 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt2 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge6 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge8 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F00LogH0 = N3.frac (11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132) (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F00LogH1 = N3.frac (781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507) (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265) := rfl
  have hInt19 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3508614720427078899121 : Int) * (781534133508802717856087324596861288540342139737835793324091830233705749164920194663313384794072873507 : Int) * (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) = (2742102165345207202810298930390716126668081449562218459435706784353643851691987778122569467670137152363435127143218646487347 : Int) * 5099723848424126622913969 * 2343634471227680448662160869823853006720069736913109413261091060242154947102453907568979679431140360265 := rfl
  have hBridge23 : ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH1) = N3.frac (2742102165345207202810298930390716126668081449562218459435706784353643851691987778122569467670137152363435127143218646487347) (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 + (2742102165345207202810298930390716126668081449562218459435706784353643851691987778122569467670137152363435127143218646487347 : Int) * 1) * (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) = (11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132 : Int) * 1 * 11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH1)) = N3.frac (11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132) (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132 : Int) * 11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 = (11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132 : Int) * 11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F00LogY ^ 2) * q11EdgeS001G013082F00LogH1)) = q11EdgeS001G013082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 0 5 q11EdgeS001G013082F00LogH1 q11EdgeS001G013082F00LogH0 q11EdgeS001G013082F00LogH1_exact hBridge32
theorem q11EdgeS001G013082F00LogP0_exact : (q11EdgeS001G013082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F00LogP0 := by
  have hBridge1 : q11EdgeS001G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082F00LogP1_exact : (q11EdgeS001G013082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F00LogP1 := by
  have hBridge1 : q11EdgeS001G013082F00LogP1 = N3.frac (3508614720427078899121) (5099723848424126622913969) := rfl
  have hBridge2 : q11EdgeS001G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt4 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge8 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge10 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3508614720427078899121 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 1 * 5099723848424126622913969 := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogP0 * (q11EdgeS001G013082F00LogY ^ 2)) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3508614720427078899121 : Int) * 5099723848424126622913969 = (3508614720427078899121 : Int) * 5099723848424126622913969 := rfl
  have hBridge19 : (q11EdgeS001G013082F00LogP0 * (q11EdgeS001G013082F00LogY ^ 2)) = q11EdgeS001G013082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 0 q11EdgeS001G013082F00LogP0 q11EdgeS001G013082F00LogP1 q11EdgeS001G013082F00LogP0_exact hBridge19
theorem q11EdgeS001G013082F00LogP2_exact : (q11EdgeS001G013082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F00LogP2 := by
  have hBridge1 : q11EdgeS001G013082F00LogP2 = N3.frac (12310377256397589024297067708314405294572641) (26007183330185784411072025315529832054000775332961) := rfl
  have hBridge2 : q11EdgeS001G013082F00LogP1 = N3.frac (3508614720427078899121) (5099723848424126622913969) := rfl
  have hBridge3 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt4 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge8 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge10 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge9.trans hBridge8
  have hInt11 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26007183330185784411072025315529832054000775332961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3508614720427078899121 : Int) * (3508614720427078899121 : Int) * (26007183330185784411072025315529832054000775332961 : Int) = (12310377256397589024297067708314405294572641 : Int) * 5099723848424126622913969 * 5099723848424126622913969 := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogP1 * (q11EdgeS001G013082F00LogY ^ 2)) = N3.frac (12310377256397589024297067708314405294572641) (26007183330185784411072025315529832054000775332961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26007183330185784411072025315529832054000775332961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26007183330185784411072025315529832054000775332961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12310377256397589024297067708314405294572641 : Int) * 26007183330185784411072025315529832054000775332961 = (12310377256397589024297067708314405294572641 : Int) * 26007183330185784411072025315529832054000775332961 := rfl
  have hBridge19 : (q11EdgeS001G013082F00LogP1 * (q11EdgeS001G013082F00LogY ^ 2)) = q11EdgeS001G013082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 1 q11EdgeS001G013082F00LogP1 q11EdgeS001G013082F00LogP2 q11EdgeS001G013082F00LogP1_exact hBridge19
theorem q11EdgeS001G013082F00LogP3_exact : (q11EdgeS001G013082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F00LogP3 := by
  have hBridge1 : q11EdgeS001G013082F00LogP3 = N3.frac (43192370855807297389585608089003973002318818873627417234445548561) (132629453059286841869066809463062017969399817490891507653840708818033032209) := rfl
  have hBridge2 : q11EdgeS001G013082F00LogP2 = N3.frac (12310377256397589024297067708314405294572641) (26007183330185784411072025315529832054000775332961) := rfl
  have hBridge3 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt4 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge8 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge10 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge9.trans hBridge8
  have hInt11 : (26007183330185784411072025315529832054000775332961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132629453059286841869066809463062017969399817490891507653840708818033032209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12310377256397589024297067708314405294572641 : Int) * (3508614720427078899121 : Int) * (132629453059286841869066809463062017969399817490891507653840708818033032209 : Int) = (43192370855807297389585608089003973002318818873627417234445548561 : Int) * 26007183330185784411072025315529832054000775332961 * 5099723848424126622913969 := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogP2 * (q11EdgeS001G013082F00LogY ^ 2)) = N3.frac (43192370855807297389585608089003973002318818873627417234445548561) (132629453059286841869066809463062017969399817490891507653840708818033032209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132629453059286841869066809463062017969399817490891507653840708818033032209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132629453059286841869066809463062017969399817490891507653840708818033032209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43192370855807297389585608089003973002318818873627417234445548561 : Int) * 132629453059286841869066809463062017969399817490891507653840708818033032209 = (43192370855807297389585608089003973002318818873627417234445548561 : Int) * 132629453059286841869066809463062017969399817490891507653840708818033032209 := rfl
  have hBridge19 : (q11EdgeS001G013082F00LogP2 * (q11EdgeS001G013082F00LogY ^ 2)) = q11EdgeS001G013082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 2 q11EdgeS001G013082F00LogP2 q11EdgeS001G013082F00LogP3 q11EdgeS001G013082F00LogP2_exact hBridge19
theorem q11EdgeS001G013082F00LogP4_exact : (q11EdgeS001G013082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F00LogP4 := by
  have hBridge1 : q11EdgeS001G013082F00LogP4 = N3.frac (151545388194831031300041784440092888367455571408248502249167137292008965160250825714881) (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521) := rfl
  have hBridge2 : q11EdgeS001G013082F00LogP3 = N3.frac (43192370855807297389585608089003973002318818873627417234445548561) (132629453059286841869066809463062017969399817490891507653840708818033032209) := rfl
  have hBridge3 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt4 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge8 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge10 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge9.trans hBridge8
  have hInt11 : (132629453059286841869066809463062017969399817490891507653840708818033032209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43192370855807297389585608089003973002318818873627417234445548561 : Int) * (3508614720427078899121 : Int) * (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 : Int) = (151545388194831031300041784440092888367455571408248502249167137292008965160250825714881 : Int) * 132629453059286841869066809463062017969399817490891507653840708818033032209 * 5099723848424126622913969 := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogP3 * (q11EdgeS001G013082F00LogY ^ 2)) = N3.frac (151545388194831031300041784440092888367455571408248502249167137292008965160250825714881) (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151545388194831031300041784440092888367455571408248502249167137292008965160250825714881 : Int) * 676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 = (151545388194831031300041784440092888367455571408248502249167137292008965160250825714881 : Int) * 676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 := rfl
  have hBridge19 : (q11EdgeS001G013082F00LogP3 * (q11EdgeS001G013082F00LogY ^ 2)) = q11EdgeS001G013082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 3 q11EdgeS001G013082F00LogP3 q11EdgeS001G013082F00LogP4 q11EdgeS001G013082F00LogP3_exact hBridge19
theorem q11EdgeS001G013082F00LogP5_exact : (q11EdgeS001G013082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F00LogP5 := by
  have hBridge1 : q11EdgeS001G013082F00LogP5 = N3.frac (531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601) (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849) := rfl
  have hBridge2 : q11EdgeS001G013082F00LogP4 = N3.frac (151545388194831031300041784440092888367455571408248502249167137292008965160250825714881) (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521) := rfl
  have hBridge3 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt4 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge8 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge10 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge9.trans hBridge8
  have hInt11 : (676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151545388194831031300041784440092888367455571408248502249167137292008965160250825714881 : Int) * (3508614720427078899121 : Int) * (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 : Int) = (531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601 : Int) * 676373584769893347377247004278168255907668033741157117824268704254590172323940521664929200413027521 * 5099723848424126622913969 := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogP4 * (q11EdgeS001G013082F00LogY ^ 2)) = N3.frac (531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601) (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601 : Int) * 3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 = (531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601 : Int) * 3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 := rfl
  have hBridge19 : (q11EdgeS001G013082F00LogP4 * (q11EdgeS001G013082F00LogY ^ 2)) = q11EdgeS001G013082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 4 q11EdgeS001G013082F00LogP4 q11EdgeS001G013082F00LogP5 q11EdgeS001G013082F00LogP4_exact hBridge19
theorem q11EdgeS001G013082F00LogP6_exact : (q11EdgeS001G013082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F00LogP6 := by
  have hBridge1 : q11EdgeS001G013082F00LogP6 = N3.frac (1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721) (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681) := rfl
  have hBridge2 : q11EdgeS001G013082F00LogP5 = N3.frac (531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601) (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849) := rfl
  have hBridge3 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hInt4 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge8 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge10 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge9.trans hBridge8
  have hInt11 : (3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (531714379833220221889220367811807805033346644927945896770293699642374986967025459946488365642862615307519601 : Int) * (3508614720427078899121 : Int) * (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 : Int) = (1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721 : Int) * 3449318500695142740372964801925871664802055675715911562615063420131627270243374460809214416969291731009932851647058412340849 * 5099723848424126622913969 := rfl
  have hBridge15 : (q11EdgeS001G013082F00LogP5 * (q11EdgeS001G013082F00LogY ^ 2)) = N3.frac (1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721) (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721 : Int) * 17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 = (1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721 : Int) * 17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 := rfl
  have hBridge19 : (q11EdgeS001G013082F00LogP5 * (q11EdgeS001G013082F00LogY ^ 2)) = q11EdgeS001G013082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00LogY ^ 2) 5 q11EdgeS001G013082F00LogP5 q11EdgeS001G013082F00LogP6 q11EdgeS001G013082F00LogP5_exact hBridge19
def q11EdgeS001G013082F00LogPositive : QI := ⟨((2344063265741 : Rat) / 1099511627776), ((2344063265743 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F00LogPositive_exact : logPos q11EdgeS001G013082F00LogArgument q11EdgeS001G013082F00LogK = q11EdgeS001G013082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082F00LogArgument q11EdgeS001G013082F00LogK q11EdgeS001G013082F00LogDown q11EdgeS001G013082F00LogUp q11EdgeS001G013082F00LogY q11EdgeS001G013082F00LogH0 q11EdgeS001G013082F00LogP6 q11EdgeS001G013082F00LogPositive
    q11EdgeS001G013082F00LogDown_exact q11EdgeS001G013082F00LogUp_exact q11EdgeS001G013082F00LogY_exact q11EdgeS001G013082F00LogH0_exact q11EdgeS001G013082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F00LogDown = N3.frac (1158745188537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082F00LogUp = N3.frac (579372594269) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082F00LogY = N3.frac (59233560761) (2258256816313) := rfl
  have hBridge7 : q11EdgeS001G013082F00LogH0 = N3.frac (11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132) (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785) := rfl
  have hBridge8 : q11EdgeS001G013082F00LogP6 = N3.frac (1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721) (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158745188537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158745188536 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258256816313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258256816312 rfl
  have hInt15 : (0 : Int) * 2258256816313 ≤ (59233560761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59233560761 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G013082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59233560761 : Int) * (11954630707074014802595133337603536034665790997805195782920630457540442135244984494482050524266265985101780766084200617407529132 : Int) * (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 : Int) = (708115344362785048333732251035835777837829133396620882049130130247149009832838368674405408952997771171113851777149625313322591139199589452 : Int) * 2258256816313 * 11951888604908669595392323038673145318539122916355633564461194750756088491393292506703927954798595847949417330957057398761041785 := rfl
  have hBridge21 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0) = N3.frac (708115344362785048333732251035835777837829133396620882049130130247149009832838368674405408952997771171113851777149625313322591139199589452) (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (708115344362785048333732251035835777837829133396620882049130130247149009832838368674405408952997771171113851777149625313322591139199589452 : Int) * (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 : Int) = (1416230688725570096667464502071671555675658266793241764098260260494298019665676737348810817905995542342227703554299250626645182278399178904 : Int) * 1 * 26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) = N3.frac (1416230688725570096667464502071671555675658266793241764098260260494298019665676737348810817905995542342227703554299250626645182278399178904) (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39724028712661048515833138276609581699144358550187850889697153084598965478194312478892395811857532459022695481044489410732520199559162759993762189154485030056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59233560761 : Int) * (1865580900145591607508161727777126636052927710335281400582058945249001757691421424218763448165214965774248883953709114068209170721 : Int) * (39724028712661048515833138276609581699144358550187850889697153084598965478194312478892395811857532459022695481044489410732520199559162759993762189154485030056153 : Int) = (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681 : Int) * 2258256816313 * 17590571818805571817898586737890011554020162839521587840931771194258767198775198270308578912864863134014777759491931927378956489016769729050831419681 := rfl
  have hBridge31 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) = N3.frac (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681) (39724028712661048515833138276609581699144358550187850889697153084598965478194312478892395811857532459022695481044489410732520199559162759993762189154485030056153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258256816313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59233560761 : Int) * (59233560761 : Int) * (5099723848424126622913969 : Int) = (3508614720427078899121 : Int) * 2258256816313 * 2258256816313 := rfl
  have hBridge36 : (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) = N3.frac (3508614720427078899121) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G013082F00LogY ^ 2) = (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogY) := pow_two q11EdgeS001G013082F00LogY
  have hBridge38 : (q11EdgeS001G013082F00LogY ^ 2) = N3.frac (3508614720427078899121) (5099723848424126622913969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5099723848424126622913969 - (3508614720427078899121 : Int) * 1) * (5099723848424126622913969 : Int) = (5096215233703699544014848 : Int) * 1 * 5099723848424126622913969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2)) = N3.frac (5096215233703699544014848) (5099723848424126622913969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39724028712661048515833138276609581699144358550187850889697153084598965478194312478892395811857532459022695481044489410732520199559162759993762189154485030056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5099723848424126622913969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39696698544197322899686726347285835655590420925940231718098779189402903640650488514983340636058046738617094441472980261407217464277787004849605640428805974654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5096215233703699544014848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681 : Int) * 5099723848424126622913969 * (39696698544197322899686726347285835655590420925940231718098779189402903640650488514983340636058046738617094441472980261407217464277787004849605640428805974654976 : Int) = (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681 : Int) * 39724028712661048515833138276609581699144358550187850889697153084598965478194312478892395811857532459022695481044489410732520199559162759993762189154485030056153 * (5096215233703699544014848 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))) = N3.frac (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681) (39696698544197322899686726347285835655590420925940231718098779189402903640650488514983340636058046738617094441472980261407217464277787004849605640428805974654976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39696698544197322899686726347285835655590420925940231718098779189402903640650488514983340636058046738617094441472980261407217464277787004849605640428805974654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681 : Int) * (19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 : Int) = (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681 : Int) * 1 * 39696698544197322899686726347285835655590420925940231718098779189402903640650488514983340636058046738617094441472980261407217464277787004849605640428805974654976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2)))) = N3.frac (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681) (19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G013082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G013082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G013082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G013082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((579372594269 : Int) * 1099511627776 - (1158745188537 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G013082F00LogUp - q11EdgeS001G013082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158745188537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158745188537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158745188537 : Int) = (1 : Int) * 1099511627776 * (1158745188537 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G013082F00LogUp - q11EdgeS001G013082F00LogDown) / q11EdgeS001G013082F00LogDown) = N3.frac (1) (1158745188537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2547204823252661552729898273950841121233718676081164868578004997986686316941739679711431024147057999061263559994516233440296453957824666144516361927515050040360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1416230688725570096667464502071671555675658266793241764098260260494298019665676737348810817905995542342227703554299250626645182278399178904 : Int) * 19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 - (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681 : Int) * 26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705) * (2547204823252661552729898273950841121233718676081164868578004997986686316941739679711431024147057999061263559994516233440296453957824666144516361927515050040360960 : Int) = (133655859450406158747337653613415355980280137468019983902892760937592306350207589079058683540704222725470147057754005543782175392423019116882965429695104543168653 : Int) * 26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 * 19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) = N3.frac (133655859450406158747337653613415355980280137468019983902892760937592306350207589079058683540704222725470147057754005543782175392423019116882965429695104543168653) (2547204823252661552729898273950841121233718676081164868578004997986686316941739679711431024147057999061263559994516233440296453957824666144516361927515050040360960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G013082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2547204823252661552729898273950841121233718676081164868578004997986686316941739679711431024147057999061263559994516233440296453957824666144516361927515050040360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (242920381856218486092557742495617019770976894004932867868233203695934898084806411715643980421739387422682147979213355392484326740057436575366626923324112896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((133655859450406158747337653613415355980280137468019983902892760937592306350207589079058683540704222725470147057754005543782175392423019116882965429695104543168653 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2547204823252661552729898273950841121233718676081164868578004997986686316941739679711431024147057999061263559994516233440296453957824666144516361927515050040360960) * (242920381856218486092557742495617019770976894004932867868233203695934898084806411715643980421739387422682147979213355392484326740057436575366626923324112896000000000000000000000 : Int) = (517885149392055004670033229158159442092596501275526434113315149507887616056742614202183840785187803366315399931187209366247247422970737348297883271124094459937918613491141153021 : Int) * 2547204823252661552729898273950841121233718676081164868578004997986686316941739679711431024147057999061263559994516233440296453957824666144516361927515050040360960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) + ((q11EdgeS001G013082F00LogK : Rat) * L2.lo)) = N3.frac (517885149392055004670033229158159442092596501275526434113315149507887616056742614202183840785187803366315399931187209366247247422970737348297883271124094459937918613491141153021) (242920381856218486092557742495617019770976894004932867868233203695934898084806411715643980421739387422682147979213355392484326740057436575366626923324112896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7641614469757984658189694821852523363701156028243494605734014993960058950825219039134293072441173997183790679983548700320889361873473998433549085782545150121082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1416230688725570096667464502071671555675658266793241764098260260494298019665676737348810817905995542342227703554299250626645182278399178904 : Int) * 19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 + (110504999603334974229626361505701172062632626742085498523410569299890317888810610019919281663180134641815506676808466719478747812359775678681 : Int) * 26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705) * (7641614469757984658189694821852523363701156028243494605734014993960058950825219039134293072441173997183790679983548700320889361873473998433549085782545150121082880 : Int) = (400967578351218476327101810534813998097652710763449854196905405404182752913648905598091595396496837891748288053910720305544466318411576724647532104602340902090329 : Int) * 26990433909848675304623089279515259122854159973224652849762181719074711946174715837751971552495198430713031811270470298644911532049262638705 * 19848349272098661449843363173642917827795210462970115859049389594701451820325244257491670318029023369308547220736490130703608732138893502424802820214402987327488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) = N3.frac (400967578351218476327101810534813998097652710763449854196905405404182752913648905598091595396496837891748288053910720305544466318411576724647532104602340902090329) (7641614469757984658189694821852523363701156028243494605734014993960058950825219039134293072441173997183790679983548700320889361873473998433549085782545150121082880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7641614469757984658189694821852523363701156028243494605734014993960058950825219039134293072441173997183790679983548700320889361873473998433549085782545150121082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158745188537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (849068274417553850909966091316947040411239558693721622859334999328895438980579893237143674715685999687087853331505411146765484652608222048172120642505016680120320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((400967578351218476327101810534813998097652710763449854196905405404182752913648905598091595396496837891748288053910720305544466318411576724647532104602340902090329 : Int) * 1158745188537 + (1 : Int) * 7641614469757984658189694821852523363701156028243494605734014993960058950825219039134293072441173997183790679983548700320889361873473998433549085782545150121082880) * (849068274417553850909966091316947040411239558693721622859334999328895438980579893237143674715685999687087853331505411146765484652608222048172120642505016680120320 : Int) = (44551953150868134306038429936510775728180513482615411241513275727145603005131975843750840839296214525113692288977176487261633650704104266334244277225027397285841 : Int) * 7641614469757984658189694821852523363701156028243494605734014993960058950825219039134293072441173997183790679983548700320889361873473998433549085782545150121082880 * 1158745188537 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) + ((q11EdgeS001G013082F00LogUp - q11EdgeS001G013082F00LogDown) / q11EdgeS001G013082F00LogDown)) = N3.frac (44551953150868134306038429936510775728180513482615411241513275727145603005131975843750840839296214525113692288977176487261633650704104266334244277225027397285841) (849068274417553850909966091316947040411239558693721622859334999328895438980579893237143674715685999687087853331505411146765484652608222048172120642505016680120320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G013082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (849068274417553850909966091316947040411239558693721622859334999328895438980579893237143674715685999687087853331505411146765484652608222048172120642505016680120320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (80973460618739495364185914165205673256992298001644289289411067898644966028268803905214660140579795807560715993071118464161442246685812191788875641108037632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((44551953150868134306038429936510775728180513482615411241513275727145603005131975843750840839296214525113692288977176487261633650704104266334244277225027397285841 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 849068274417553850909966091316947040411239558693721622859334999328895438980579893237143674715685999687087853331505411146765484652608222048172120642505016680120320) * (80973460618739495364185914165205673256992298001644289289411067898644966028268803905214660140579795807560715993071118464161442246685812191788875641108037632000000000000000000000 : Int) = (172628383130754881857149342970636269486087665145128340242811320126085778751820621100834055845886882175298709578961190872173539904834826190939860955965539181116773241881796945153 : Int) * 849068274417553850909966091316947040411239558693721622859334999328895438980579893237143674715685999687087853331505411146765484652608222048172120642505016680120320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) + ((q11EdgeS001G013082F00LogUp - q11EdgeS001G013082F00LogDown) / q11EdgeS001G013082F00LogDown)) + ((q11EdgeS001G013082F00LogK : Rat) * L2.hi)) = N3.frac (172628383130754881857149342970636269486087665145128340242811320126085778751820621100834055845886882175298709578961190872173539904834826190939860955965539181116773241881796945153) (80973460618739495364185914165205673256992298001644289289411067898644966028268803905214660140579795807560715993071118464161442246685812191788875641108037632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (242920381856218486092557742495617019770976894004932867868233203695934898084806411715643980421739387422682147979213355392484326740057436575366626923324112896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344063265741 : Int) * 242920381856218486092557742495617019770976894004932867868233203695934898084806411715643980421739387422682147979213355392484326740057436575366626923324112896000000000000000000000 ≤ (517885149392055004670033229158159442092596501275526434113315149507887616056742614202183840785187803366315399931187209366247247422970737348297883271124094459937918613491141153021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137066967539625289806947584196928784760787024568386943834289711019862301760498949454764675538120856180605332964160621053249414675088918098197358530791418689053603313901209911296 rfl
  have hInt114 : (517885149392055004670033229158159442092596501275526434113315149507887616056742614202183840785187803366315399931187209366247247422970737348297883271124094459937918613491141153021 : Int) * 1099511627776 < ((2344063265741 : Int)+1) * 242920381856218486092557742495617019770976894004932867868233203695934898084806411715643980421739387422682147979213355392484326740057436575366626923324112896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105853414316593196285610158298688235010189869436545924033943492676072596324307462260879304883618531242076815015052734339234912064968518477169268392532694206946396686098790088703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) + ((q11EdgeS001G013082F00LogK : Rat) * L2.lo))) = N3.frac (2344063265741) 1099511627776 := root129_rdn_cert (2344063265741 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (80973460618739495364185914165205673256992298001644289289411067898644966028268803905214660140579795807560715993071118464161442246685812191788875641108037632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344063265743 : Int)-1) * 80973460618739495364185914165205673256992298001644289289411067898644966028268803905214660140579795807560715993071118464161442246685812191788875641108037632000000000000000000000 < (172628383130754881857149342970636269486087665145128340242811320126085778751820621100834055845886882175298709578961190872173539904834826190939860955965539181116773241881796945153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41549731482140407445479871181287999279707419241141275894583629986465057463706501705061436913911842529847987832136303637961375112013630734756807680257025774135136549079223369727 rfl
  have hInt118 : (172628383130754881857149342970636269486087665145128340242811320126085778751820621100834055845886882175298709578961190872173539904834826190939860955965539181116773241881796945153 : Int) * 1099511627776 ≤ (2344063265743 : Int) * 80973460618739495364185914165205673256992298001644289289411067898644966028268803905214660140579795807560715993071118464161442246685812191788875641108037632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39423729136599087918706042983917673977284878760503013394827437912179908564562302200153223226667953277712728160934814826200067134672181457032067960851011857864863450920776630272 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) + ((q11EdgeS001G013082F00LogUp - q11EdgeS001G013082F00LogDown) / q11EdgeS001G013082F00LogDown)) + ((q11EdgeS001G013082F00LogK : Rat) * L2.hi))) = N3.frac (2344063265743) 1099511627776 := root129_rup_cert (2344063265743 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G013082F00LogPositive.lo = N3.frac (2344063265741) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G013082F00LogPositive.hi = N3.frac (2344063265743) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344063265741 : Int) * 1099511627776 = (2344063265741 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) + ((q11EdgeS001G013082F00LogK : Rat) * L2.lo))) = q11EdgeS001G013082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344063265743 : Int) * 1099511627776 = (2344063265743 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F00LogY * q11EdgeS001G013082F00LogP6) / ((1 : Rat) - (q11EdgeS001G013082F00LogY ^ 2))))) + ((q11EdgeS001G013082F00LogUp - q11EdgeS001G013082F00LogDown) / q11EdgeS001G013082F00LogDown)) + ((q11EdgeS001G013082F00LogK : Rat) * L2.hi))) = q11EdgeS001G013082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G013082F00LogValue : QI := ⟨((2344063265741 : Rat) / 1099511627776), ((2344063265743 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F00LogValue_exact : logI q11EdgeS001G013082F00LogArgument = q11EdgeS001G013082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082F00LogArgument q11EdgeS001G013082F00LogK q11EdgeS001G013082F00LogPositive q11EdgeS001G013082F00LogValue q11EdgeS001G013082F00LogK_exact q11EdgeS001G013082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F00LogArgument = N3.frac (51632255272342975996410147728687033693881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (51632255272342975996410147728687033693881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51632255272342975996410147728687033693880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F00LogPositive.lo = N3.frac (2344063265741) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082F00LogPositive.hi = N3.frac (2344063265743) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082F00LogValue.lo = N3.frac (2344063265741) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082F00LogValue.hi = N3.frac (2344063265743) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2344063265741 : Int) * 1099511627776 = (2344063265741 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082F00LogPositive.lo = q11EdgeS001G013082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2344063265743 : Int) * 1099511627776 = (2344063265743 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082F00LogPositive.hi = q11EdgeS001G013082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082F00AtanMagnitude : Rat := ((227108566470379049109 : Rat) / 7345359631250000000)
def q11EdgeS001G013082F00AtanReduced : Rat := ((7345359631250000000 : Rat) / 227108566470379049109)
def q11EdgeS001G013082F00AtanRatio : Rat := ((7345359631250000000 : Rat) / 227108566470379049109)
def q11EdgeS001G013082F00AtanDown : Rat := ((17780721463 : Rat) / 549755813888)
def q11EdgeS001G013082F00AtanUp : Rat := ((35561442927 : Rat) / 1099511627776)
def q11EdgeS001G013082F00AtanIndex : Nat := 0
theorem q11EdgeS001G013082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082F00AtanArgument = q11EdgeS001G013082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082F00AtanArgument = N3.frac (227108566470379049109) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (227108566470379049109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227108566470379049109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082F00AtanMagnitude = N3.frac (227108566470379049109) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227108566470379049109 : Int) * 7345359631250000000 = (227108566470379049109 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082F00AtanArgument = q11EdgeS001G013082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082F00AtanMagnitude = q11EdgeS001G013082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G013082F00AtanMagnitude = N3.frac (227108566470379049109) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (227108566470379049109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219763206839129049108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (227108566470379049109 : Int) = (7345359631250000000 : Int) * 1 * (227108566470379049109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082F00AtanMagnitude) = N3.frac (7345359631250000000) (227108566470379049109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082F00AtanReduced = N3.frac (7345359631250000000) (227108566470379049109) := rfl
  have hInt14 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 227108566470379049109 = (7345359631250000000 : Int) * 227108566470379049109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082F00AtanMagnitude) = q11EdgeS001G013082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082F00AtanIndex_exact : atIdx q11EdgeS001G013082F00AtanReduced = q11EdgeS001G013082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G013082F00AtanReduced = N3.frac (7345359631250000000) (227108566470379049109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (227108566470379049109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227108566470379049108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 227108566470379049109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168345689420379049108 rfl
  have hBridge13 : q11EdgeS001G013082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082F00AtanIndex]
theorem q11EdgeS001G013082F00AtanRatio_exact : (q11EdgeS001G013082F00AtanReduced - (q11EdgeS001G013082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082F00AtanReduced * ((q11EdgeS001G013082F00AtanIndex : Rat) / 4)) = q11EdgeS001G013082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G013082F00AtanReduced = N3.frac (7345359631250000000) (227108566470379049109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 227108566470379049109) * (227108566470379049109 : Int) = (7345359631250000000 : Int) * 227108566470379049109 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082F00AtanReduced - ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (227108566470379049109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227108566470379049109 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082F00AtanReduced * ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082F00AtanReduced * ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (227108566470379049109 : Int) = (7345359631250000000 : Int) * 227108566470379049109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F00AtanReduced - ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F00AtanReduced * ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (227108566470379049109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082F00AtanRatio = N3.frac (7345359631250000000) (227108566470379049109) := rfl
  have hInt35 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (227108566470379049109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 227108566470379049109 = (7345359631250000000 : Int) * 227108566470379049109 := rfl
  have hBridge38 : ((q11EdgeS001G013082F00AtanReduced - ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F00AtanReduced * ((q11EdgeS001G013082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082F00AtanDown_exact : rdn q11EdgeS001G013082F00AtanRatio = q11EdgeS001G013082F00AtanDown := by
  have hBridge1 : q11EdgeS001G013082F00AtanRatio = N3.frac (7345359631250000000) (227108566470379049109) := rfl
  have hInt2 : 0 < (227108566470379049109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35561442926 : Int) * 227108566470379049109 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213744793124145347066 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((35561442926 : Int)+1) * 227108566470379049109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13363773346233702042 rfl
  have hBridge5 : (rdn q11EdgeS001G013082F00AtanRatio) = N3.frac (35561442926) 1099511627776 := root129_rdn_cert (35561442926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35561442926 : Int) * 549755813888 = (17780721463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082F00AtanRatio) = q11EdgeS001G013082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082F00AtanUp_exact : rup q11EdgeS001G013082F00AtanRatio = q11EdgeS001G013082F00AtanUp := by
  have hBridge1 : q11EdgeS001G013082F00AtanRatio = N3.frac (7345359631250000000) (227108566470379049109) := rfl
  have hInt2 : 0 < (227108566470379049109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35561442927 : Int)-1) * 227108566470379049109 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213744793124145347065 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (35561442927 : Int) * 227108566470379049109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13363773346233702043 rfl
  have hBridge5 : (rup q11EdgeS001G013082F00AtanRatio) = N3.frac (35561442927) 1099511627776 := root129_rup_cert (35561442927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F00AtanUp = N3.frac (35561442927) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35561442927 : Int) * 1099511627776 = (35561442927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082F00AtanRatio) = q11EdgeS001G013082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082F00AtanH0 : Rat := ((8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G013082F00AtanH1 : Rat := ((9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G013082F00AtanH2 : Rat := ((19117357522792062813120368423469521865611399594578131809053662467033864437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G013082F00AtanH3 : Rat := ((9035690197129749688604671311511193316007428703135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G013082F00AtanH4 : Rat := ((3321700617438527130698663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G013082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F00AtanP1 : Rat := ((316154055744788860369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G013082F00AtanP2 : Rat := ((99953386963879062203686739119753778816161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G013082F00AtanP3 : Rat := ((31600668674058673212141946228661595953581626823224845149623409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G013082F00AtanP4 : Rat := ((9990679565550948852589069071294709488602970628084104636287196718708011078634777921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G013082F00AtanP5 : Rat := ((3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G013082F00AtanP6 : Rat := ((998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G013082F00AtanH6_exact : hsum (-q11EdgeS001G013082F00AtanDown ^ 2) 6 0 = q11EdgeS001G013082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge8 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (-316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082F00AtanH5_exact : hsum (-q11EdgeS001G013082F00AtanDown ^ 2) 5 1 = q11EdgeS001G013082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge8 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (-316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-316154055744788860369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH6)) = q11EdgeS001G013082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F00AtanDown ^ 2) 5 0 q11EdgeS001G013082F00AtanH6 q11EdgeS001G013082F00AtanH5 q11EdgeS001G013082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98e267f34c6201d0 : q11EdgeS001G013082F00AtanH4 = N3.frac (3321700617438527130698663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanH4_exact : hsum (-q11EdgeS001G013082F00AtanDown ^ 2) 4 2 = q11EdgeS001G013082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge8 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (-316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F00AtanH4 = N3.frac (3321700617438527130698663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98e267f34c6201d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-316154055744788860369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-316154055744788860369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH5) = N3.frac (-316154055744788860369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-316154055744788860369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321700617438527130698663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH5)) = N3.frac (3321700617438527130698663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321700617438527130698663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321700617438527130698663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH5)) = q11EdgeS001G013082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F00AtanDown ^ 2) 4 1 q11EdgeS001G013082F00AtanH5 q11EdgeS001G013082F00AtanH4 q11EdgeS001G013082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a5c8f4029092531f : q11EdgeS001G013082F00AtanH3 = N3.frac (9035690197129749688604671311511193316007428703135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanH3_exact : hsum (-q11EdgeS001G013082F00AtanDown ^ 2) 3 3 = q11EdgeS001G013082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge8 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (-316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F00AtanH3 = N3.frac (9035690197129749688604671311511193316007428703135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5c8f4029092531f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F00AtanH4 = N3.frac (3321700617438527130698663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98e267f34c6201d0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-316154055744788860369 : Int) * (3321700617438527130698663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1050169122173159682946941560115409730521986647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH4) = N3.frac (-1050169122173159682946941560115409730521986647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1050169122173159682946941560115409730521986647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035690197129749688604671311511193316007428703135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH4)) = N3.frac (9035690197129749688604671311511193316007428703135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035690197129749688604671311511193316007428703135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035690197129749688604671311511193316007428703135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH4)) = q11EdgeS001G013082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F00AtanDown ^ 2) 3 2 q11EdgeS001G013082F00AtanH4 q11EdgeS001G013082F00AtanH3 q11EdgeS001G013082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5754213794967311 : q11EdgeS001G013082F00AtanH2 = N3.frac (19117357522792062813120368423469521865611399594578131809053662467033864437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanH2_exact : hsum (-q11EdgeS001G013082F00AtanDown ^ 2) 2 4 = q11EdgeS001G013082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge8 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (-316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F00AtanH2 = N3.frac (19117357522792062813120368423469521865611399594578131809053662467033864437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5754213794967311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F00AtanH3 = N3.frac (9035690197129749688604671311511193316007428703135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5c8f4029092531f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-316154055744788860369 : Int) * (9035690197129749688604671311511193316007428703135 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2856670102276001129754965352478537716614895255635944371370936267556815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH3) = N3.frac (-2856670102276001129754965352478537716614895255635944371370936267556815) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2856670102276001129754965352478537716614895255635944371370936267556815 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19117357522792062813120368423469521865611399594578131809053662467033864437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH3)) = N3.frac (19117357522792062813120368423469521865611399594578131809053662467033864437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19117357522792062813120368423469521865611399594578131809053662467033864437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19117357522792062813120368423469521865611399594578131809053662467033864437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH3)) = q11EdgeS001G013082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F00AtanDown ^ 2) 2 3 q11EdgeS001G013082F00AtanH3 q11EdgeS001G013082F00AtanH2 q11EdgeS001G013082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24d5154dc4a3eda9 : q11EdgeS001G013082F00AtanH1 = N3.frac (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanH1_exact : hsum (-q11EdgeS001G013082F00AtanDown ^ 2) 1 5 = q11EdgeS001G013082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge8 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (-316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F00AtanH1 = N3.frac (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24d5154dc4a3eda9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F00AtanH2 = N3.frac (19117357522792062813120368423469521865611399594578131809053662467033864437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5754213794967311
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-316154055744788860369 : Int) * (19117357522792062813120368423469521865611399594578131809053662467033864437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6044030115953860502849741085716429925661487419345273461217716522948205649265582960763267797253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH2) = N3.frac (-6044030115953860502849741085716429925661487419345273461217716522948205649265582960763267797253) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6044030115953860502849741085716429925661487419345273461217716522948205649265582960763267797253 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH2)) = N3.frac (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH2)) = q11EdgeS001G013082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F00AtanDown ^ 2) 1 4 q11EdgeS001G013082F00AtanH2 q11EdgeS001G013082F00AtanH1 q11EdgeS001G013082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_afd5acf89f102c21 : q11EdgeS001G013082F00AtanH0 = N3.frac (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanH0_exact : hsum (-q11EdgeS001G013082F00AtanDown ^ 2) 0 6 = q11EdgeS001G013082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge8 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (-316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F00AtanH0 = N3.frac (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_afd5acf89f102c21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F00AtanH1 = N3.frac (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24d5154dc4a3eda9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-316154055744788860369 : Int) * (9630928729605339675302814597296442524629509306806959215948286412518707197775108773588147710373627 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3044857178453735120817190075754386120134571836383980708906105748343578050752502965560090554409317521282295332523088363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH1) = N3.frac (-3044857178453735120817190075754386120134571836383980708906105748343578050752502965560090554409317521282295332523088363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3044857178453735120817190075754386120134571836383980708906105748343578050752502965560090554409317521282295332523088363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH1)) = N3.frac (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F00AtanDown ^ 2)) * q11EdgeS001G013082F00AtanH1)) = q11EdgeS001G013082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F00AtanDown ^ 2) 0 5 q11EdgeS001G013082F00AtanH1 q11EdgeS001G013082F00AtanH0 q11EdgeS001G013082F00AtanH1_exact hBridge33
theorem q11EdgeS001G013082F00AtanP0_exact : (q11EdgeS001G013082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_576d230d1a688ef4 : q11EdgeS001G013082F00AtanP1 = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanP1_exact : (q11EdgeS001G013082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G013082F00AtanP1 = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_576d230d1a688ef4
  have hBridge2 : q11EdgeS001G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge10 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (316154055744788860369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00AtanP0 * (q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316154055744788860369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (316154055744788860369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F00AtanP0 * (q11EdgeS001G013082F00AtanDown ^ 2)) = q11EdgeS001G013082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00AtanDown ^ 2) 0 q11EdgeS001G013082F00AtanP0 q11EdgeS001G013082F00AtanP1 q11EdgeS001G013082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84b481393b0b9d33 : q11EdgeS001G013082F00AtanP2 = N3.frac (99953386963879062203686739119753778816161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanP2_exact : (q11EdgeS001G013082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G013082F00AtanP2 = N3.frac (99953386963879062203686739119753778816161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b481393b0b9d33
  have hBridge2 : q11EdgeS001G013082F00AtanP1 = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_576d230d1a688ef4
  have hBridge3 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge10 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316154055744788860369 : Int) * (316154055744788860369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (99953386963879062203686739119753778816161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00AtanP1 * (q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (99953386963879062203686739119753778816161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99953386963879062203686739119753778816161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (99953386963879062203686739119753778816161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F00AtanP1 * (q11EdgeS001G013082F00AtanDown ^ 2)) = q11EdgeS001G013082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00AtanDown ^ 2) 1 q11EdgeS001G013082F00AtanP1 q11EdgeS001G013082F00AtanP2 q11EdgeS001G013082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ffa5da4fc6f39879 : q11EdgeS001G013082F00AtanP3 = N3.frac (31600668674058673212141946228661595953581626823224845149623409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanP3_exact : (q11EdgeS001G013082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G013082F00AtanP3 = N3.frac (31600668674058673212141946228661595953581626823224845149623409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffa5da4fc6f39879
  have hBridge2 : q11EdgeS001G013082F00AtanP2 = N3.frac (99953386963879062203686739119753778816161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b481393b0b9d33
  have hBridge3 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge10 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99953386963879062203686739119753778816161 : Int) * (316154055744788860369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (31600668674058673212141946228661595953581626823224845149623409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00AtanP2 * (q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (31600668674058673212141946228661595953581626823224845149623409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31600668674058673212141946228661595953581626823224845149623409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (31600668674058673212141946228661595953581626823224845149623409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F00AtanP2 * (q11EdgeS001G013082F00AtanDown ^ 2)) = q11EdgeS001G013082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00AtanDown ^ 2) 2 q11EdgeS001G013082F00AtanP2 q11EdgeS001G013082F00AtanP3 q11EdgeS001G013082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aa1c97fbea9a7ed5 : q11EdgeS001G013082F00AtanP4 = N3.frac (9990679565550948852589069071294709488602970628084104636287196718708011078634777921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanP4_exact : (q11EdgeS001G013082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G013082F00AtanP4 = N3.frac (9990679565550948852589069071294709488602970628084104636287196718708011078634777921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa1c97fbea9a7ed5
  have hBridge2 : q11EdgeS001G013082F00AtanP3 = N3.frac (31600668674058673212141946228661595953581626823224845149623409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffa5da4fc6f39879
  have hBridge3 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge10 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31600668674058673212141946228661595953581626823224845149623409 : Int) * (316154055744788860369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9990679565550948852589069071294709488602970628084104636287196718708011078634777921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00AtanP3 * (q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (9990679565550948852589069071294709488602970628084104636287196718708011078634777921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9990679565550948852589069071294709488602970628084104636287196718708011078634777921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9990679565550948852589069071294709488602970628084104636287196718708011078634777921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F00AtanP3 * (q11EdgeS001G013082F00AtanDown ^ 2)) = q11EdgeS001G013082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00AtanDown ^ 2) 3 q11EdgeS001G013082F00AtanP3 q11EdgeS001G013082F00AtanP4 q11EdgeS001G013082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eec40aef34c4be25 : q11EdgeS001G013082F00AtanP5 = N3.frac (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanP5_exact : (q11EdgeS001G013082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G013082F00AtanP5 = N3.frac (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eec40aef34c4be25
  have hBridge2 : q11EdgeS001G013082F00AtanP4 = N3.frac (9990679565550948852589069071294709488602970628084104636287196718708011078634777921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa1c97fbea9a7ed5
  have hBridge3 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge10 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9990679565550948852589069071294709488602970628084104636287196718708011078634777921 : Int) * (316154055744788860369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00AtanP4 * (q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F00AtanP4 * (q11EdgeS001G013082F00AtanDown ^ 2)) = q11EdgeS001G013082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00AtanDown ^ 2) 4 q11EdgeS001G013082F00AtanP4 q11EdgeS001G013082F00AtanP5 q11EdgeS001G013082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_69d71381e2907dae : q11EdgeS001G013082F00AtanP6 = N3.frac (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanP6_exact : (q11EdgeS001G013082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G013082F00AtanP6 = N3.frac (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_69d71381e2907dae
  have hBridge2 : q11EdgeS001G013082F00AtanP5 = N3.frac (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eec40aef34c4be25
  have hBridge3 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17780721463 : Int) * (17780721463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (316154055744788860369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F00AtanDown ^ 2) = (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanDown) := pow_two q11EdgeS001G013082F00AtanDown
  have hBridge10 : (q11EdgeS001G013082F00AtanDown ^ 2) = N3.frac (316154055744788860369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3158593864295517636782178663091327433545017340470223849805237825146322551007564737075642347150993112849 : Int) * (316154055744788860369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F00AtanP5 * (q11EdgeS001G013082F00AtanDown ^ 2)) = N3.frac (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F00AtanP5 * (q11EdgeS001G013082F00AtanDown ^ 2)) = q11EdgeS001G013082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F00AtanDown ^ 2) 5 q11EdgeS001G013082F00AtanP5 q11EdgeS001G013082F00AtanP6 q11EdgeS001G013082F00AtanP5_exact hBridge19
def q11EdgeS001G013082F00AtanSeries : QI := ⟨((610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Rat) / (45045 * 2 ^ 507)), ((610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G013082F00AtanShifted : QI := ⟨((610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Rat) / (45045 * 2 ^ 507)), ((610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G013082F00AtanPositive : QI := ⟨((553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221 : Rat) / (859165191650390625 * 2 ^ 507)), ((553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G013082F00AtanValue : QI := ⟨((1691559775347 : Rat) / 1099511627776), ((1691559775349 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c209ad89d0599e03 : q11EdgeS001G013082F00AtanSeries.lo = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4af93750907fc35 : q11EdgeS001G013082F00AtanSeries.hi = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanSeries_exact : atser q11EdgeS001G013082F00AtanRatio = q11EdgeS001G013082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082F00AtanRatio q11EdgeS001G013082F00AtanDown q11EdgeS001G013082F00AtanUp q11EdgeS001G013082F00AtanH0 q11EdgeS001G013082F00AtanP6 q11EdgeS001G013082F00AtanSeries
    q11EdgeS001G013082F00AtanDown_exact q11EdgeS001G013082F00AtanUp_exact q11EdgeS001G013082F00AtanH0_exact q11EdgeS001G013082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F00AtanDown = N3.frac (17780721463) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082F00AtanUp = N3.frac (35561442927) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082F00AtanH0 = N3.frac (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_afd5acf89f102c21
  have hBridge7 : q11EdgeS001G013082F00AtanP6 = N3.frac (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_69d71381e2907dae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17780721463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17780721463 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17780721463 : Int) * (8734744036933985974994182742532093411294348408782033472375307439577187681996468922221667594128869574983995527797916427797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (155310050771323389139720046390284596284522307362630600251048046582113676662453833655559282634578764039845617162612425754410407707011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanH0) = N3.frac (155310050771323389139720046390284596284522307362630600251048046582113676662453833655559282634578764039845617162612425754410407707011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17780721463 : Int) * (998602260647633143749877355804740926220738019032395923540798182334157745236727590737682183006062955387508387180374520781281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (17755868648897690919223608603975044624007575970709424690015577196780346058758368288513785594248597449987881862030599294034062605334103 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanP6) = N3.frac (17755868648897690919223608603975044624007575970709424690015577196780346058758368288513785594248597449987881862030599294034062605334103) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17755868648897690919223608603975044624007575970709424690015577196780346058758368288513785594248597449987881862030599294034062605334103 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (17755868648897690919223608603975044624007575970709424690015577196780346058758368288513785594248597449987881862030599294034062605334103 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanP6) / (13 : Rat)) = N3.frac (17755868648897690919223608603975044624007575970709424690015577196780346058758368288513785594248597449987881862030599294034062605334103) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((155310050771323389139720046390284596284522307362630600251048046582113676662453833655559282634578764039845617162612425754410407707011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (17755868648897690919223608603975044624007575970709424690015577196780346058758368288513785594248597449987881862030599294034062605334103 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanH0) - ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanP6) / (13 : Rat))) = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((155310050771323389139720046390284596284522307362630600251048046582113676662453833655559282634578764039845617162612425754410407707011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (17755868648897690919223608603975044624007575970709424690015577196780346058758368288513785594248597449987881862030599294034062605334103 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (610214573875113344402443873929761593603756939218923143862037228013563281180120096256521199547107831434687874059053760990602551173965539884514546215898316687 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanH0) + ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanP6) / (13 : Rat))) = N3.frac (610214573875113344402443873929761593603756939218923143862037228013563281180120096256521199547107831434687874059053760990602551173965539884514546215898316687) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35561442927 : Int) * 549755813888 - (17780721463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G013082F00AtanUp - q11EdgeS001G013082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((610214573875113344402443873929761593603756939218923143862037228013563281180120096256521199547107831434687874059053760990602551173965539884514546215898316687 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanH0) + ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F00AtanUp - q11EdgeS001G013082F00AtanDown)) = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082F00AtanSeries.lo = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c209ad89d0599e03
  have hBridge52 : q11EdgeS001G013082F00AtanSeries.hi = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4af93750907fc35
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanH0) - ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanP6) / (13 : Rat))) = q11EdgeS001G013082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanH0) + ((q11EdgeS001G013082F00AtanDown * q11EdgeS001G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F00AtanUp - q11EdgeS001G013082F00AtanDown)) = q11EdgeS001G013082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_94406bd9104aeb55 : q11EdgeS001G013082F00AtanShifted.lo = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7cd254d1d2857e81 : q11EdgeS001G013082F00AtanShifted.hi = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanShifted_exact : atanS q11EdgeS001G013082F00AtanReduced = q11EdgeS001G013082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082F00AtanReduced q11EdgeS001G013082F00AtanRatio q11EdgeS001G013082F00AtanIndex q11EdgeS001G013082F00AtanSeries q11EdgeS001G013082F00AtanShifted
    q11EdgeS001G013082F00AtanIndex_exact q11EdgeS001G013082F00AtanRatio_exact q11EdgeS001G013082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F00AtanSeries.lo = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c209ad89d0599e03
  have hBridge5 : q11EdgeS001G013082F00AtanSeries.hi = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4af93750907fc35
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082F00AtanSeries.lo) = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082F00AtanSeries.hi) = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082F00AtanShifted.lo = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94406bd9104aeb55
  have hBridge17 : q11EdgeS001G013082F00AtanShifted.hi = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cd254d1d2857e81
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082F00AtanSeries.lo) = q11EdgeS001G013082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082F00AtanSeries.hi) = q11EdgeS001G013082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ad352e091d0ea62a : q11EdgeS001G013082F00AtanPositive.lo = N3.frac (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_990a2b1418c06ebd : q11EdgeS001G013082F00AtanPositive.hi = N3.frac (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F00AtanPositive_exact : atanP q11EdgeS001G013082F00AtanMagnitude = q11EdgeS001G013082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082F00AtanMagnitude q11EdgeS001G013082F00AtanReduced q11EdgeS001G013082F00AtanShifted q11EdgeS001G013082F00AtanPositive
    q11EdgeS001G013082F00AtanReduced_exact q11EdgeS001G013082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F00AtanMagnitude = N3.frac (227108566470379049109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (227108566470379049109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219763206839129049108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082F00AtanShifted.lo = N3.frac (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94406bd9104aeb55
  have hBridge24 : q11EdgeS001G013082F00AtanShifted.hi = N3.frac (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cd254d1d2857e81
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (610214573892278769628149912755760622804932864053206054425555736984565566976790612610907960088894841738947517106037941180100080632989643163869226490754498447 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F00AtanShifted.hi) = N3.frac (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (610214573875113344279395704192900595533537331593376084617664726536546968078312146282833401359912339195287339890910980662186529870093486776858492360932982897 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F00AtanShifted.lo) = N3.frac (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082F00AtanPositive.lo = N3.frac (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad352e091d0ea62a
  have hBridge46 : q11EdgeS001G013082F00AtanPositive.hi = N3.frac (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_990a2b1418c06ebd
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F00AtanShifted.hi) = q11EdgeS001G013082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F00AtanShifted.lo) = q11EdgeS001G013082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082F00AtanValue_exact : atanI q11EdgeS001G013082F00AtanArgument = q11EdgeS001G013082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082F00AtanArgument q11EdgeS001G013082F00AtanMagnitude q11EdgeS001G013082F00AtanPositive q11EdgeS001G013082F00AtanValue
    q11EdgeS001G013082F00AtanMagnitude_exact q11EdgeS001G013082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F00AtanArgument = N3.frac (227108566470379049109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (227108566470379049109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227108566470379049109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F00AtanPositive.lo = N3.frac (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad352e091d0ea62a
  have hBridge10 : q11EdgeS001G013082F00AtanPositive.hi = N3.frac (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_990a2b1418c06ebd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691559775347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 128418993019498739127216948593195558906054171547925301520851541681386872358326695797615408164968342996756970008304263042453787660539835702544891099966545742201263275114496 rfl
  have hInt13 : (553824288149588724150414465540160167733473608737557600778022873709800422484962987951814797458018512118606544879364281075763574889287327555794212372624828911908353753226221 : Int) * 1099511627776 < ((1691559775347 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 231566065409899968232998212279849372274606572993114379734702314949204794778022340639681714171018846355932704519346965958059374744512428775207021803508654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G013082F00AtanPositive.lo) = N3.frac (1691559775347) 1099511627776 := root129_rdn_cert (1691559775347 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691559775349 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128418997579044679570925320355469682182943523252639067503841922085725413112201702491692885527709907001656061266582221155459860450616745919489799795066687210190240871350271 rfl
  have hInt17 : (553824288149916128657920304539331926805083711879184597013819118153025995168326604447341004060473147440251880917052955740901534041552356703173539318412860229986505407587347 : Int) * 1099511627776 ≤ (1691559775349 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 231566060850354027789289840517575248997717221288400613751711934544866254024147333945604236808277282351033613261069007845053301954435518558262113108408512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G013082F00AtanPositive.hi) = N3.frac (1691559775349) 1099511627776 := root129_rup_cert (1691559775349 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082F00AtanValue.lo = N3.frac (1691559775347) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082F00AtanValue.hi = N3.frac (1691559775349) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691559775347 : Int) * 1099511627776 = (1691559775347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082F00AtanPositive.lo) = q11EdgeS001G013082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691559775349 : Int) * 1099511627776 = (1691559775349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082F00AtanPositive.hi) = q11EdgeS001G013082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082F00 : EV := ⟨⟨((369233964585 : Rat) / 1099511627776), ((369233964589 : Rat) / 1099511627776)⟩, ⟨((2344063265741 : Rat) / 2199023255552), ((2344063265743 : Rat) / 2199023255552)⟩, ⟨((1691559775347 : Rat) / 1099511627776), ((1691559775349 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082F00AtU_exact : edge q11EdgeS001G013082F00U q11EdgeS001G013082Y = q11EdgeS001G013082F00 := by
  refine q11Edge082_exact q11EdgeS001G013082F00U q11EdgeS001G013082Y q11EdgeS001G013082F00LogArgument q11EdgeS001G013082F00AtanArgument q11EdgeS001G013082F00LogValue q11EdgeS001G013082F00AtanValue q11EdgeS001G013082F00
    q11EdgeS001G013082F00LogArgument_exact q11EdgeS001G013082F00AtanArgument_exact q11EdgeS001G013082F00LogValue_exact q11EdgeS001G013082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F00U = N3.frac (227108566470379049109) (78256693740363205000) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (78256693740363205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78256693740363204999 rfl
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (227108566470379049109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227108566470379049109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082F00LogValue.lo = N3.frac (2344063265741) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082F00LogValue.hi = N3.frac (2344063265743) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2344063265741 : Int) * (2199023255552 : Int) = (2344063265741 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.lo) = N3.frac (2344063265741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2344063265743 : Int) * (2199023255552 : Int) = (2344063265743 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.hi) = N3.frac (2344063265743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082F00AtanValue.lo = N3.frac (1691559775347) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082F00AtanValue.hi = N3.frac (1691559775349) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2344063265741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145040010189 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.lo) - (1 : Rat)) = N3.frac (145040010189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227108566470379049109 : Int) * (145040010189 : Int) * (172088289437669314886012764160000 : Int) = (32939828794872961049461491371601 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.lo) - (1 : Rat))) = N3.frac (32939828794872961049461491371601) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1691559775347 : Int) * (1075551808985433218037579776 : Int) = (155313936096002159509921875 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.lo) = N3.frac (155313936096002159509921875) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((32939828794872961049461491371601 : Int) * 1075551808985433218037579776 + (155313936096002159509921875 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (57790058570233306571048991371601 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.lo)) = N3.frac (57790058570233306571048991371601) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2344063265743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145040010191 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.hi) - (1 : Rat)) = N3.frac (145040010191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227108566470379049109 : Int) * (145040010191 : Int) * (172088289437669314886012764160000 : Int) = (32939828795327178182402249469819 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.hi) - (1 : Rat))) = N3.frac (32939828795327178182402249469819) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1691559775349 : Int) * (1075551808985433218037579776 : Int) = (155313936096185793500703125 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.hi) = N3.frac (155313936096185793500703125) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((32939828795327178182402249469819 : Int) * 1075551808985433218037579776 + (155313936096185793500703125 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (57790058570716905142514749469819 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.hi)) = N3.frac (57790058570716905142514749469819) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (369233964585 : Int) * 172088289437669314886012764160000 ≤ (57790058570233306571048991371601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105980750461663225120597135589376 rfl
  have hInt80 : (57790058570233306571048991371601 : Int) * 1099511627776 < ((369233964585 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66107538976006089765415628570623 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.lo))) = N3.frac (369233964585) 1099511627776 := root129_rdn_cert (369233964585 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((369233964589 : Int)-1) * 172088289437669314886012764160000 < (57790058570716905142514749469819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121438134651119233280086108012543 rfl
  have hInt84 : (57790058570716905142514749469819 : Int) * 1099511627776 ≤ (369233964589 : Int) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50650154786550081605926656147456 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.hi))) = N3.frac (369233964589) 1099511627776 := root129_rup_cert (369233964589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082F00.g.lo = N3.frac (369233964585) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (369233964585 : Int) * 1099511627776 = (369233964585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.lo))) = q11EdgeS001G013082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082F00.g.hi = N3.frac (369233964589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (369233964589 : Int) * 1099511627776 = (369233964589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F00AtanValue.hi))) = q11EdgeS001G013082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082F00.l.lo = N3.frac (2344063265741) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2344063265741 : Int) * 2199023255552 = (2344063265741 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.lo) = q11EdgeS001G013082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082F00.l.hi = N3.frac (2344063265743) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2344063265743 : Int) * 2199023255552 = (2344063265743 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F00LogValue.hi) = q11EdgeS001G013082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082F00.a.lo = N3.frac (1691559775347) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691559775347 : Int) * 1099511627776 = (1691559775347 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082F00AtanValue.lo = q11EdgeS001G013082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082F00.a.hi = N3.frac (1691559775349) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691559775349 : Int) * 1099511627776 = (1691559775349 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082F00AtanValue.hi = q11EdgeS001G013082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082F00_exact : edge (q11EdgeS001G013082X + frequencyEdge 0) q11EdgeS001G013082Y = q11EdgeS001G013082F00 := by
  rw [q11EdgeS001G013082F00U_exact]
  exact q11EdgeS001G013082F00AtU_exact

end Li2Lean.P0.Q11Data
end
