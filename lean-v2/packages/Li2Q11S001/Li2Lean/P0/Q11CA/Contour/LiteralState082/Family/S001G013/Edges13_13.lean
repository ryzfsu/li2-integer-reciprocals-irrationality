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
def q11EdgeS001G013082F04U : Rat := ((540135341431831869109 : Rat) / 78256693740363205000)
def q11EdgeS001G013082F04LogArgument : Rat := ((291800141371793986074169488016172508453881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082F04AtanArgument : Rat := ((540135341431831869109 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082F04U_exact : q11EdgeS001G013082X + frequencyEdge 4 = q11EdgeS001G013082F04U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 2 + (9 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (540135341431831869109 : Int) * 78256693740363205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G013082X + frequencyEdge 4) = N3.frac (540135341431831869109) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082F04U = N3.frac (540135341431831869109) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (540135341431831869109 : Int) * 78256693740363205000 = (540135341431831869109 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X + frequencyEdge 4) = q11EdgeS001G013082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082F04LogArgument_exact : q11EdgeS001G013082F04U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082F04LogArgument := by
  have hBridge1 : q11EdgeS001G013082F04U = N3.frac (540135341431831869109) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (540135341431831869109 : Int) * (540135341431831869109 : Int) * (6124110115173001632499805317872025000000 : Int) = (291746187063681588938192925516172508453881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082F04U * q11EdgeS001G013082F04U) = N3.frac (291746187063681588938192925516172508453881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04U ^ 2) = (q11EdgeS001G013082F04U * q11EdgeS001G013082F04U) := pow_two q11EdgeS001G013082F04U
  have hBridge8 : (q11EdgeS001G013082F04U ^ 2) = N3.frac (291746187063681588938192925516172508453881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((291746187063681588938192925516172508453881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (291800141371793986074169488016172508453881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082F04U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (291800141371793986074169488016172508453881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082F04LogArgument = N3.frac (291800141371793986074169488016172508453881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291800141371793986074169488016172508453881 : Int) * 6124110115173001632499805317872025000000 = (291800141371793986074169488016172508453881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082F04U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082F04AtanArgument_exact : q11EdgeS001G013082F04U / q11EdgeS001G013082Y = q11EdgeS001G013082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G013082F04U = N3.frac (540135341431831869109) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (540135341431831869109 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (540135341431831869109 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082F04U / q11EdgeS001G013082Y) = N3.frac (540135341431831869109) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082F04AtanArgument = N3.frac (540135341431831869109) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (540135341431831869109 : Int) * 7345359631250000000 = (540135341431831869109 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082F04U / q11EdgeS001G013082Y) = q11EdgeS001G013082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082F04LogK : Int := 6
def q11EdgeS001G013082F04LogDown : Rat := ((818582318469 : Rat) / 1099511627776)
def q11EdgeS001G013082F04LogUp : Rat := ((409291159235 : Rat) / 549755813888)
def q11EdgeS001G013082F04LogY : Rat := ((-280929309307 : Rat) / 1918093946245)
theorem q11EdgeS001G013082F04LogK_exact : logRed q11EdgeS001G013082F04LogArgument = q11EdgeS001G013082F04LogK := by
  have hBridge1 : q11EdgeS001G013082F04LogArgument = N3.frac (291800141371793986074169488016172508453881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1357706689438644363263683175338365911479 : Int) * 291800141371793986074169488016172508453881 + (64691685235714454634722700016047339593184 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082F04LogArgument.num = (291800141371793986074169488016172508453881 : Int) ∧ q11EdgeS001G013082F04LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-1357706689438644363263683175338365911479) (64691685235714454634722700016047339593184) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 291800141371793986074169488016172508453881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (291800141371793986074169488016172508453881 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 291800141371793986074169488016172508453881 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195971523685536052239993770171904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291800141371793986074169488016172508453881 : Int) * 1 * (195971523685536052239993770171904800000000 : Int) = (291800141371793986074169488016172508453881 : Int) * 6124110115173001632499805317872025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082F04LogArgument / pow2z (5 : Int)) = N3.frac (291800141371793986074169488016172508453881) (195971523685536052239993770171904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195971523685536052239993770171904800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195971523685536052239993770171904799999999 rfl
  have hInt41 : (4 : Int) * 195971523685536052239993770171904800000000 < (291800141371793986074169488016172508453881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91514329373237749262533383360898325361642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G013082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 291800141371793986074169488016172508453881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G013082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G013082F04LogDown_exact : rdn (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK) = q11EdgeS001G013082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogArgument = N3.frac (291800141371793986074169488016172508453881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391943047371072104479987540343809600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291800141371793986074169488016172508453881 : Int) * 1 * (391943047371072104479987540343809600000000 : Int) = (291800141371793986074169488016172508453881 : Int) * 6124110115173001632499805317872025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK) = N3.frac (291800141371793986074169488016172508453881) (391943047371072104479987540343809600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391943047371072104479987540343809600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818582318469 : Int) * 391943047371072104479987540343809600000000 ≤ (291800141371793986074169488016172508453881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150828594338367249106024043448316934598656 rfl
  have hInt18 : (291800141371793986074169488016172508453881 : Int) * 1099511627776 < ((818582318469 : Int)+1) * 391943047371072104479987540343809600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241114453032704855373963496895492665401343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK)) = N3.frac (818582318469) 1099511627776 := root129_rdn_cert (818582318469 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F04LogDown = N3.frac (818582318469) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818582318469 : Int) * 1099511627776 = (818582318469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK)) = q11EdgeS001G013082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F04LogUp_exact : rup (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK) = q11EdgeS001G013082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogArgument = N3.frac (291800141371793986074169488016172508453881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391943047371072104479987540343809600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291800141371793986074169488016172508453881 : Int) * 1 * (391943047371072104479987540343809600000000 : Int) = (291800141371793986074169488016172508453881 : Int) * 6124110115173001632499805317872025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK) = N3.frac (291800141371793986074169488016172508453881) (391943047371072104479987540343809600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391943047371072104479987540343809600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818582318470 : Int)-1) * 391943047371072104479987540343809600000000 < (291800141371793986074169488016172508453881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150828594338367249106024043448316934598655 rfl
  have hInt18 : (291800141371793986074169488016172508453881 : Int) * 1099511627776 ≤ (818582318470 : Int) * 391943047371072104479987540343809600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241114453032704855373963496895492665401344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK)) = N3.frac (818582318470) 1099511627776 := root129_rup_cert (818582318470 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F04LogUp = N3.frac (409291159235) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818582318470 : Int) * 549755813888 = (409291159235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082F04LogArgument / pow2z q11EdgeS001G013082F04LogK)) = q11EdgeS001G013082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F04LogY_exact : logCoordinate q11EdgeS001G013082F04LogDown = q11EdgeS001G013082F04LogY := by
  have hBridge1 : q11EdgeS001G013082F04LogDown = N3.frac (818582318469) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818582318469 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280929309307 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082F04LogDown - (1 : Rat)) = N3.frac (-280929309307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818582318469 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918093946245 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082F04LogDown + (1 : Rat)) = N3.frac (1918093946245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280929309307 : Int) * 1099511627776 * (1918093946245 : Int) = (-280929309307 : Int) * 1099511627776 * (1918093946245 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082F04LogDown - (1 : Rat)) / (q11EdgeS001G013082F04LogDown + (1 : Rat))) = N3.frac (-280929309307) (1918093946245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082F04LogDown = ((q11EdgeS001G013082F04LogDown - (1 : Rat)) / (q11EdgeS001G013082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082F04LogDown = N3.frac (-280929309307) (1918093946245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt23 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280929309307 : Int) * 1918093946245 = (-280929309307 : Int) * 1918093946245 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082F04LogDown = q11EdgeS001G013082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082F04LogH0 : Rat := ((470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612 : Rat) / 467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125)
def q11EdgeS001G013082F04LogH1 : Rat := ((42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263 : Rat) / 126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125)
def q11EdgeS001G013082F04LogH2 : Rat := ((7009671940146108071779628272916197011595733060501338039433072799301818214112 : Rat) / 34510597815598147837052463064910650725995061218864798137876906277386510828125)
def q11EdgeS001G013082F04LogH3 : Rat := ((1362780499120339594029122647112817087804690434427263 : Rat) / 9380213713251400801289877930911607198023183640433125)
def q11EdgeS001G013082F04LogH4 : Rat := ((41180219744288259136982516 : Rat) / 364229354275549978010402475)
def q11EdgeS001G013082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F04LogP1 : Rat := ((78921276827708076820249 : Rat) / 3679084386621716949600025)
def q11EdgeS001G013082F04LogP2 : Rat := ((6228567936115731841420807868923219934656422001 : Rat) / 13535661923883695239956533810839260026007480000625)
def q11EdgeS001G013082F04LogP3 : Rat := ((491566534326376028345379746791608178017396243429108279673775565898249 : Rat) / 49798842446750574079440783643449712447323320662142565855522231280500015625)
def q11EdgeS001G013082F04LogP4 : Rat := ((38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001 : Rat) / 183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625)
def q11EdgeS001G013082F04LogP5 : Rat := ((3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249 : Rat) / 674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625)
def q11EdgeS001G013082F04LogP6 : Rat := ((241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001 : Rat) / 2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625)
theorem q11EdgeS001G013082F04LogH6_exact : hsum (q11EdgeS001G013082F04LogY ^ 2) 6 0 = q11EdgeS001G013082F04LogH6 := by
  have hBridge1 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt2 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge6 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge8 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082F04LogH5_exact : hsum (q11EdgeS001G013082F04LogY ^ 2) 5 1 = q11EdgeS001G013082F04LogH5 := by
  have hBridge1 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt2 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge6 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge8 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78921276827708076820249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3679084386621716949600025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH6)) = q11EdgeS001G013082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 5 0 q11EdgeS001G013082F04LogH6 q11EdgeS001G013082F04LogH5 q11EdgeS001G013082F04LogH6_exact hBridge32
theorem q11EdgeS001G013082F04LogH4_exact : hsum (q11EdgeS001G013082F04LogY ^ 2) 4 2 = q11EdgeS001G013082F04LogH4 := by
  have hBridge1 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt2 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge6 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge8 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogH4 = N3.frac (41180219744288259136982516) (364229354275549978010402475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40469928252838886445600275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78921276827708076820249 : Int) * (1 : Int) * (40469928252838886445600275 : Int) = (78921276827708076820249 : Int) * 3679084386621716949600025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH5) = N3.frac (78921276827708076820249) (40469928252838886445600275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40469928252838886445600275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364229354275549978010402475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40469928252838886445600275 + (78921276827708076820249 : Int) * 9) * (364229354275549978010402475 : Int) = (41180219744288259136982516 : Int) * 9 * 40469928252838886445600275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH5)) = N3.frac (41180219744288259136982516) (364229354275549978010402475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364229354275549978010402475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364229354275549978010402475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41180219744288259136982516 : Int) * 364229354275549978010402475 = (41180219744288259136982516 : Int) * 364229354275549978010402475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH5)) = q11EdgeS001G013082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 4 1 q11EdgeS001G013082F04LogH5 q11EdgeS001G013082F04LogH4 q11EdgeS001G013082F04LogH5_exact hBridge32
theorem q11EdgeS001G013082F04LogH3_exact : hsum (q11EdgeS001G013082F04LogY ^ 2) 3 3 = q11EdgeS001G013082F04LogH3 := by
  have hBridge1 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt2 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge6 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge8 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogH3 = N3.frac (1362780499120339594029122647112817087804690434427263) (9380213713251400801289877930911607198023183640433125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F04LogH4 = N3.frac (41180219744288259136982516) (364229354275549978010402475) := rfl
  have hInt19 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364229354275549978010402475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1340030530464485828755696847273086742574740520061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78921276827708076820249 : Int) * (41180219744288259136982516 : Int) * (1340030530464485828755696847273086742574740520061875 : Int) = (3249995522264823610489399977104335032849987766484 : Int) * 3679084386621716949600025 * 364229354275549978010402475 := rfl
  have hBridge23 : ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH4) = N3.frac (3249995522264823610489399977104335032849987766484) (1340030530464485828755696847273086742574740520061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1340030530464485828755696847273086742574740520061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9380213713251400801289877930911607198023183640433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1340030530464485828755696847273086742574740520061875 + (3249995522264823610489399977104335032849987766484 : Int) * 7) * (9380213713251400801289877930911607198023183640433125 : Int) = (1362780499120339594029122647112817087804690434427263 : Int) * 7 * 1340030530464485828755696847273086742574740520061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH4)) = N3.frac (1362780499120339594029122647112817087804690434427263) (9380213713251400801289877930911607198023183640433125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9380213713251400801289877930911607198023183640433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9380213713251400801289877930911607198023183640433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1362780499120339594029122647112817087804690434427263 : Int) * 9380213713251400801289877930911607198023183640433125 = (1362780499120339594029122647112817087804690434427263 : Int) * 9380213713251400801289877930911607198023183640433125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH4)) = q11EdgeS001G013082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 3 2 q11EdgeS001G013082F04LogH4 q11EdgeS001G013082F04LogH3 q11EdgeS001G013082F04LogH4_exact hBridge32
theorem q11EdgeS001G013082F04LogH2_exact : hsum (q11EdgeS001G013082F04LogY ^ 2) 2 4 = q11EdgeS001G013082F04LogH2 := by
  have hBridge1 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt2 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge6 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge8 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogH2 = N3.frac (7009671940146108071779628272916197011595733060501338039433072799301818214112) (34510597815598147837052463064910650725995061218864798137876906277386510828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F04LogH3 = N3.frac (1362780499120339594029122647112817087804690434427263) (9380213713251400801289877930911607198023183640433125) := rfl
  have hInt19 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9380213713251400801289877930911607198023183640433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78921276827708076820249 : Int) * (1362780499120339594029122647112817087804690434427263 : Int) * (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) = (107552377026478504369135659934066866396720816728378411857691543824516048487 : Int) * 3679084386621716949600025 * 9380213713251400801289877930911607198023183640433125 := rfl
  have hBridge23 : ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH3) = N3.frac (107552377026478504369135659934066866396720816728378411857691543824516048487) (34510597815598147837052463064910650725995061218864798137876906277386510828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34510597815598147837052463064910650725995061218864798137876906277386510828125 + (107552377026478504369135659934066866396720816728378411857691543824516048487 : Int) * 5) * (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) = (7009671940146108071779628272916197011595733060501338039433072799301818214112 : Int) * 5 * 34510597815598147837052463064910650725995061218864798137876906277386510828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH3)) = N3.frac (7009671940146108071779628272916197011595733060501338039433072799301818214112) (34510597815598147837052463064910650725995061218864798137876906277386510828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7009671940146108071779628272916197011595733060501338039433072799301818214112 : Int) * 34510597815598147837052463064910650725995061218864798137876906277386510828125 = (7009671940146108071779628272916197011595733060501338039433072799301818214112 : Int) * 34510597815598147837052463064910650725995061218864798137876906277386510828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH3)) = q11EdgeS001G013082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 2 3 q11EdgeS001G013082F04LogH3 q11EdgeS001G013082F04LogH2 q11EdgeS001G013082F04LogH3_exact hBridge32
theorem q11EdgeS001G013082F04LogH1_exact : hsum (q11EdgeS001G013082F04LogY ^ 2) 1 5 = q11EdgeS001G013082F04LogH1 := by
  have hBridge1 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt2 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge6 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge8 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogH1 = N3.frac (42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263) (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F04LogH2 = N3.frac (7009671940146108071779628272916197011595733060501338039433072799301818214112) (34510597815598147837052463064910650725995061218864798137876906277386510828125) := rfl
  have hInt19 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34510597815598147837052463064910650725995061218864798137876906277386510828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78921276827708076820249 : Int) * (7009671940146108071779628272916197011595733060501338039433072799301818214112 : Int) * (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) = (553212259659688556177946524317913522762358698226242381660938973109714245562740874770916656819153888 : Int) * 3679084386621716949600025 * 34510597815598147837052463064910650725995061218864798137876906277386510828125 := rfl
  have hBridge23 : ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH2) = N3.frac (553212259659688556177946524317913522762358698226242381660938973109714245562740874770916656819153888) (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 + (553212259659688556177946524317913522762358698226242381660938973109714245562740874770916656819153888 : Int) * 3) * (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) = (42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263 : Int) * 3 * 126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH2)) = N3.frac (42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263) (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263 : Int) * 126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 = (42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263 : Int) * 126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH2)) = q11EdgeS001G013082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 1 4 q11EdgeS001G013082F04LogH2 q11EdgeS001G013082F04LogH1 q11EdgeS001G013082F04LogH2_exact hBridge32
theorem q11EdgeS001G013082F04LogH0_exact : hsum (q11EdgeS001G013082F04LogY ^ 2) 0 6 = q11EdgeS001G013082F04LogH0 := by
  have hBridge1 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt2 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge6 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge8 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F04LogH0 = N3.frac (470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612) (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F04LogH1 = N3.frac (42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263) (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125) := rfl
  have hInt19 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78921276827708076820249 : Int) * (42875679458442580743046731745171901761657971005203877423671216048026100540826039891822976506909388263 : Int) * (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) = (3383803367715823631883239860368602449164390710950129645303001404116111480567179730896613144115374150450458710320630801337487 : Int) * 3679084386621716949600025 * 126967401596348676560606355662561964716686836920932905126030831224749158885789897051156179550270703125 := rfl
  have hBridge23 : ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH1) = N3.frac (3383803367715823631883239860368602449164390710950129645303001404116111480567179730896613144115374150450458710320630801337487) (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 + (3383803367715823631883239860368602449164390710950129645303001404116111480567179730896613144115374150450458710320630801337487 : Int) * 1) * (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) = (470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612 : Int) * 1 * 467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH1)) = N3.frac (470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612) (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612 : Int) * 467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 = (470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612 : Int) * 467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F04LogY ^ 2) * q11EdgeS001G013082F04LogH1)) = q11EdgeS001G013082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 0 5 q11EdgeS001G013082F04LogH1 q11EdgeS001G013082F04LogH0 q11EdgeS001G013082F04LogH1_exact hBridge32
theorem q11EdgeS001G013082F04LogP0_exact : (q11EdgeS001G013082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F04LogP0 := by
  have hBridge1 : q11EdgeS001G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082F04LogP1_exact : (q11EdgeS001G013082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F04LogP1 := by
  have hBridge1 : q11EdgeS001G013082F04LogP1 = N3.frac (78921276827708076820249) (3679084386621716949600025) := rfl
  have hBridge2 : q11EdgeS001G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt4 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge8 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge10 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78921276827708076820249 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1 * 3679084386621716949600025 := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogP0 * (q11EdgeS001G013082F04LogY ^ 2)) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78921276827708076820249 : Int) * 3679084386621716949600025 = (78921276827708076820249 : Int) * 3679084386621716949600025 := rfl
  have hBridge19 : (q11EdgeS001G013082F04LogP0 * (q11EdgeS001G013082F04LogY ^ 2)) = q11EdgeS001G013082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 0 q11EdgeS001G013082F04LogP0 q11EdgeS001G013082F04LogP1 q11EdgeS001G013082F04LogP0_exact hBridge19
theorem q11EdgeS001G013082F04LogP2_exact : (q11EdgeS001G013082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F04LogP2 := by
  have hBridge1 : q11EdgeS001G013082F04LogP2 = N3.frac (6228567936115731841420807868923219934656422001) (13535661923883695239956533810839260026007480000625) := rfl
  have hBridge2 : q11EdgeS001G013082F04LogP1 = N3.frac (78921276827708076820249) (3679084386621716949600025) := rfl
  have hBridge3 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt4 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge8 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge10 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge9.trans hBridge8
  have hInt11 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13535661923883695239956533810839260026007480000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78921276827708076820249 : Int) * (78921276827708076820249 : Int) * (13535661923883695239956533810839260026007480000625 : Int) = (6228567936115731841420807868923219934656422001 : Int) * 3679084386621716949600025 * 3679084386621716949600025 := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogP1 * (q11EdgeS001G013082F04LogY ^ 2)) = N3.frac (6228567936115731841420807868923219934656422001) (13535661923883695239956533810839260026007480000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13535661923883695239956533810839260026007480000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13535661923883695239956533810839260026007480000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6228567936115731841420807868923219934656422001 : Int) * 13535661923883695239956533810839260026007480000625 = (6228567936115731841420807868923219934656422001 : Int) * 13535661923883695239956533810839260026007480000625 := rfl
  have hBridge19 : (q11EdgeS001G013082F04LogP1 * (q11EdgeS001G013082F04LogY ^ 2)) = q11EdgeS001G013082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 1 q11EdgeS001G013082F04LogP1 q11EdgeS001G013082F04LogP2 q11EdgeS001G013082F04LogP1_exact hBridge19
theorem q11EdgeS001G013082F04LogP3_exact : (q11EdgeS001G013082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F04LogP3 := by
  have hBridge1 : q11EdgeS001G013082F04LogP3 = N3.frac (491566534326376028345379746791608178017396243429108279673775565898249) (49798842446750574079440783643449712447323320662142565855522231280500015625) := rfl
  have hBridge2 : q11EdgeS001G013082F04LogP2 = N3.frac (6228567936115731841420807868923219934656422001) (13535661923883695239956533810839260026007480000625) := rfl
  have hBridge3 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt4 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge8 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge10 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge9.trans hBridge8
  have hInt11 : (13535661923883695239956533810839260026007480000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49798842446750574079440783643449712447323320662142565855522231280500015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6228567936115731841420807868923219934656422001 : Int) * (78921276827708076820249 : Int) * (49798842446750574079440783643449712447323320662142565855522231280500015625 : Int) = (491566534326376028345379746791608178017396243429108279673775565898249 : Int) * 13535661923883695239956533810839260026007480000625 * 3679084386621716949600025 := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogP2 * (q11EdgeS001G013082F04LogY ^ 2)) = N3.frac (491566534326376028345379746791608178017396243429108279673775565898249) (49798842446750574079440783643449712447323320662142565855522231280500015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49798842446750574079440783643449712447323320662142565855522231280500015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49798842446750574079440783643449712447323320662142565855522231280500015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491566534326376028345379746791608178017396243429108279673775565898249 : Int) * 49798842446750574079440783643449712447323320662142565855522231280500015625 = (491566534326376028345379746791608178017396243429108279673775565898249 : Int) * 49798842446750574079440783643449712447323320662142565855522231280500015625 := rfl
  have hBridge19 : (q11EdgeS001G013082F04LogP2 * (q11EdgeS001G013082F04LogY ^ 2)) = q11EdgeS001G013082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 2 q11EdgeS001G013082F04LogP2 q11EdgeS001G013082F04LogP3 q11EdgeS001G013082F04LogP2_exact hBridge19
theorem q11EdgeS001G013082F04LogP4_exact : (q11EdgeS001G013082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F04LogP4 := by
  have hBridge1 : q11EdgeS001G013082F04LogP4 = N3.frac (38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001) (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625) := rfl
  have hBridge2 : q11EdgeS001G013082F04LogP3 = N3.frac (491566534326376028345379746791608178017396243429108279673775565898249) (49798842446750574079440783643449712447323320662142565855522231280500015625) := rfl
  have hBridge3 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt4 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge8 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge10 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge9.trans hBridge8
  have hInt11 : (49798842446750574079440783643449712447323320662142565855522231280500015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491566534326376028345379746791608178017396243429108279673775565898249 : Int) * (78921276827708076820249 : Int) * (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 : Int) = (38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001 : Int) * 49798842446750574079440783643449712447323320662142565855522231280500015625 * 3679084386621716949600025 := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogP3 * (q11EdgeS001G013082F04LogY ^ 2)) = N3.frac (38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001) (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001 : Int) * 183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 = (38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001 : Int) * 183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 := rfl
  have hBridge19 : (q11EdgeS001G013082F04LogP3 * (q11EdgeS001G013082F04LogY ^ 2)) = q11EdgeS001G013082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 3 q11EdgeS001G013082F04LogP3 q11EdgeS001G013082F04LogP4 q11EdgeS001G013082F04LogP3_exact hBridge19
theorem q11EdgeS001G013082F04LogP5_exact : (q11EdgeS001G013082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F04LogP5 := by
  have hBridge1 : q11EdgeS001G013082F04LogP5 = N3.frac (3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249) (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625) := rfl
  have hBridge2 : q11EdgeS001G013082F04LogP4 = N3.frac (38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001) (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625) := rfl
  have hBridge3 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt4 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge8 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge10 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge9.trans hBridge8
  have hInt11 : (183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38795058534808987369309155010301968081686631627746196562945339239245215845309625711396844001 : Int) * (78921276827708076820249 : Int) * (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 : Int) = (3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249 : Int) * 183214143717674857951812923033999949086128191805097987194849684306997343269538090982909350000390625 * 3679084386621716949600025 := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogP4 * (q11EdgeS001G013082F04LogY ^ 2)) = N3.frac (3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249) (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249 : Int) * 674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 = (3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249 : Int) * 674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 := rfl
  have hBridge19 : (q11EdgeS001G013082F04LogP4 * (q11EdgeS001G013082F04LogY ^ 2)) = q11EdgeS001G013082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 4 q11EdgeS001G013082F04LogP4 q11EdgeS001G013082F04LogP5 q11EdgeS001G013082F04LogP4_exact hBridge19
theorem q11EdgeS001G013082F04LogP6_exact : (q11EdgeS001G013082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F04LogP6 := by
  have hBridge1 : q11EdgeS001G013082F04LogP6 = N3.frac (241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001) (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625) := rfl
  have hBridge2 : q11EdgeS001G013082F04LogP5 = N3.frac (3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249) (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625) := rfl
  have hBridge3 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hInt4 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge8 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge10 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge9.trans hBridge8
  have hInt11 : (674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3061755554172798989429495682972543689769248468155118553452390970474591330849567141403439644691653476687401970976249 : Int) * (78921276827708076820249 : Int) * (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 : Int) = (241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001 : Int) * 674060295559964900671016262171416335977576020420007936970955804683580090173989029402418169900329647606117440917187509765625 * 3679084386621716949600025 := rfl
  have hBridge15 : (q11EdgeS001G013082F04LogP5 * (q11EdgeS001G013082F04LogY ^ 2)) = N3.frac (241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001) (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001 : Int) * 2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 = (241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001 : Int) * 2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 := rfl
  have hBridge19 : (q11EdgeS001G013082F04LogP5 * (q11EdgeS001G013082F04LogY ^ 2)) = q11EdgeS001G013082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04LogY ^ 2) 5 q11EdgeS001G013082F04LogP5 q11EdgeS001G013082F04LogP6 q11EdgeS001G013082F04LogP5_exact hBridge19
def q11EdgeS001G013082F04LogPositive : QI := ⟨((4248332238169 : Rat) / 1099511627776), ((4248332238235 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F04LogPositive_exact : logPos q11EdgeS001G013082F04LogArgument q11EdgeS001G013082F04LogK = q11EdgeS001G013082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082F04LogArgument q11EdgeS001G013082F04LogK q11EdgeS001G013082F04LogDown q11EdgeS001G013082F04LogUp q11EdgeS001G013082F04LogY q11EdgeS001G013082F04LogH0 q11EdgeS001G013082F04LogP6 q11EdgeS001G013082F04LogPositive
    q11EdgeS001G013082F04LogDown_exact q11EdgeS001G013082F04LogUp_exact q11EdgeS001G013082F04LogY_exact q11EdgeS001G013082F04LogH0_exact q11EdgeS001G013082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F04LogDown = N3.frac (818582318469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082F04LogUp = N3.frac (409291159235) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082F04LogY = N3.frac (-280929309307) (1918093946245) := rfl
  have hBridge7 : q11EdgeS001G013082F04LogH0 = N3.frac (470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612) (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125) := rfl
  have hBridge8 : q11EdgeS001G013082F04LogP6 = N3.frac (241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001) (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818582318469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818582318468 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918093946245 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918093946244 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280929309307 : Int) * 1 < (0 : Int) * 1918093946245 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280929309306 rfl
  have hBridge16 : q11EdgeS001G013082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082F04LogY) = N3.frac (280929309307) (1918093946245) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280929309307) (1918093946245))
  have hInt18 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280929309307 : Int) * (470507588190771499796897509545160123281624572862015629966175374049837113971141577106772404885043819941489845265931575068915612 : Int) * (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 : Int) = (-132179371774135827189402908137990273158225761499004947142236139604253111823767043186916255096402713070591615383112461122033083804629200884 : Int) * 1918093946245 * 467123784823055676165014269684791520832460182151065500320872372645721002490574397375875791740928445791039386555610944267578125 := rfl
  have hBridge22 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0) = N3.frac (-132179371774135827189402908137990273158225761499004947142236139604253111823767043186916255096402713070591615383112461122033083804629200884) (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-132179371774135827189402908137990273158225761499004947142236139604253111823767043186916255096402713070591615383112461122033083804629200884 : Int) * (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 : Int) = (-264358743548271654378805816275980546316451522998009894284472279208506223647534086373832510192805426141183230766224922244066167609258401768 : Int) * 1 * 895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) = N3.frac (-264358743548271654378805816275980546316451522998009894284472279208506223647534086373832510192805426141183230766224922244066167609258401768) (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4756728571545894574149520350917310626430052126501483654438106735885735495680067313522059086703561046173416113949968550807434888443684351770645682232969970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280929309307 : Int) * (241637657669644222175369465966801028646401737415238844701893634826482599531253041331819616129939485188888094240684948208447680778221266001 : Int) * (4756728571545894574149520350917310626430052126501483654438106735885735495680067313522059086703561046173416113949968550807434888443684351770645682232969970703125 : Int) = (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307 : Int) * 1918093946245 * 2479924709036286703568809506342580519972153594977409945731949721289307387222308142175114081649188467940331499959067872120515654749977515625244140625 := rfl
  have hBridge32 : ((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) = N3.frac (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307) (4756728571545894574149520350917310626430052126501483654438106735885735495680067313522059086703561046173416113949968550807434888443684351770645682232969970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918093946245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280929309307 : Int) * (-280929309307 : Int) * (3679084386621716949600025 : Int) = (78921276827708076820249 : Int) * 1918093946245 * 1918093946245 := rfl
  have hBridge37 : (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) = N3.frac (78921276827708076820249) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082F04LogY ^ 2) = (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogY) := pow_two q11EdgeS001G013082F04LogY
  have hBridge39 : (q11EdgeS001G013082F04LogY ^ 2) = N3.frac (78921276827708076820249) (3679084386621716949600025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3679084386621716949600025 - (78921276827708076820249 : Int) * 1) * (3679084386621716949600025 : Int) = (3600163109794008872779776 : Int) * 1 * 3679084386621716949600025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2)) = N3.frac (3600163109794008872779776) (3679084386621716949600025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4756728571545894574149520350917310626430052126501483654438106735885735495680067313522059086703561046173416113949968550807434888443684351770645682232969970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3679084386621716949600025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4654690386786029410977394015807162492899631661216371115586853869398078275380322141884669119455955355022340188690416825585176735157379179985658236108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3600163109794008872779776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307 : Int) * 3679084386621716949600025 * (4654690386786029410977394015807162492899631661216371115586853869398078275380322141884669119455955355022340188690416825585176735157379179985658236108800000000000 : Int) = (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307 : Int) * 4756728571545894574149520350917310626430052126501483654438106735885735495680067313522059086703561046173416113949968550807434888443684351770645682232969970703125 * (3600163109794008872779776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))) = N3.frac (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307) (4654690386786029410977394015807162492899631661216371115586853869398078275380322141884669119455955355022340188690416825585176735157379179985658236108800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4654690386786029410977394015807162492899631661216371115586853869398078275380322141884669119455955355022340188690416825585176735157379179985658236108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307 : Int) * (2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 : Int) = (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307 : Int) * 1 * 4654690386786029410977394015807162492899631661216371115586853869398078275380322141884669119455955355022340188690416825585176735157379179985658236108800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2)))) = N3.frac (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307) (2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G013082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G013082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G013082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409291159235 : Int) * 1099511627776 - (818582318469 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G013082F04LogUp - q11EdgeS001G013082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818582318469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818582318469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818582318469 : Int) = (1 : Int) * 1099511627776 * (818582318469 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082F04LogUp - q11EdgeS001G013082F04LogDown) / q11EdgeS001G013082F04LogDown) = N3.frac (1) (818582318469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35841115978252426464525933921715151195327163791366057590018774794365202720428480492511952219810856233672019452916209557005860860711819685889568418037760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-264358743548271654378805816275980546316451522998009894284472279208506223647534086373832510192805426141183230766224922244066167609258401768 : Int) * 2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 - (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307 : Int) * 895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625) * (35841115978252426464525933921715151195327163791366057590018774794365202720428480492511952219810856233672019452916209557005860860711819685889568418037760000000000 : Int) = (-10574828848534094841730939930342078765401975308063475246418738867634855298015346848487090621304298315454177431752917838251071576130762623276023573232023524725283 : Int) * 895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 * 2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) = N3.frac (-10574828848534094841730939930342078765401975308063475246418738867634855298015346848487090621304298315454177431752917838251071576130762623276023573232023524725283) (35841115978252426464525933921715151195327163791366057590018774794365202720428480492511952219810856233672019452916209557005860860711819685889568418037760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35841115978252426464525933921715151195327163791366057590018774794365202720428480492511952219810856233672019452916209557005860860711819685889568418037760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1750054491125606760963180367271247616959334169500295780762635488006113414083421899048435166982951964534766574849424294775676799839444320600076582912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10574828848534094841730939930342078765401975308063475246418738867634855298015346848487090621304298315454177431752917838251071576130762623276023573232023524725283 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 35841115978252426464525933921715151195327163791366057590018774794365202720428480492511952219810856233672019452916209557005860860711819685889568418037760000000000) * (1750054491125606760963180367271247616959334169500295780762635488006113414083421899048435166982951964534766574849424294775676799839444320600076582912000000000000000000000 : Int) = (6761922953230076084389111931422714296122073281087104909825437314897855992927979244836936918975978237247713373353821087210222595632451981581220514958733406287108660309449 : Int) * 35841115978252426464525933921715151195327163791366057590018774794365202720428480492511952219810856233672019452916209557005860860711819685889568418037760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) + ((q11EdgeS001G013082F04LogK : Rat) * L2.lo)) = N3.frac (6761922953230076084389111931422714296122073281087104909825437314897855992927979244836936918975978237247713373353821087210222595632451981581220514958733406287108660309449) (1750054491125606760963180367271247616959334169500295780762635488006113414083421899048435166982951964534766574849424294775676799839444320600076582912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (179205579891262132322629669608575755976635818956830287950093873971826013602142402462559761099054281168360097264581047785029304303559098429447842090188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-264358743548271654378805816275980546316451522998009894284472279208506223647534086373832510192805426141183230766224922244066167609258401768 : Int) * 2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 + (67883100271694462516149797101590855969930761222907828098539615146783437478568798861591208160897775937821488746351147118790274023671720505680051971307 : Int) * 895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625) * (179205579891262132322629669608575755976635818956830287950093873971826013602142402462559761099054281168360097264581047785029304303559098429447842090188800000000000 : Int) = (-52874144232216476766813752424223325073364884720948039003765888810999175757472084870735858081836445520492629664340079924317281224360110916734672908285389620045137 : Int) * 895987303816155100954699008346438440453648678273968738241937402989027188980423319279456369943321221267509297618675794237109686990087890625 * 2327345193393014705488697007903581246449815830608185557793426934699039137690161070942334559727977677511170094345208412792588367578689589992829118054400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) = N3.frac (-52874144232216476766813752424223325073364884720948039003765888810999175757472084870735858081836445520492629664340079924317281224360110916734672908285389620045137) (179205579891262132322629669608575755976635818956830287950093873971826013602142402462559761099054281168360097264581047785029304303559098429447842090188800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (179205579891262132322629669608575755976635818956830287950093873971826013602142402462559761099054281168360097264581047785029304303559098429447842090188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818582318469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (19911731099029125813625518845397306219626202106314476438899319330202890400238044718062195677672697907595566362731227531669922700395455381049760232243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52874144232216476766813752424223325073364884720948039003765888810999175757472084870735858081836445520492629664340079924317281224360110916734672908285389620045137 : Int) * 818582318469 + (1 : Int) * 179205579891262132322629669608575755976635818956830287950093873971826013602142402462559761099054281168360097264581047785029304303559098429447842090188800000000000) * (19911731099029125813625518845397306219626202106314476438899319330202890400238044718062195677672697907595566362731227531669922700395455381049760232243200000000000 : Int) = (-5874904914666394987451268043390335212637996437147427294094297712494423739608790581379969742091000019888001983522836450411403477692870247240940708658909957782793 : Int) * 179205579891262132322629669608575755976635818956830287950093873971826013602142402462559761099054281168360097264581047785029304303559098429447842090188800000000000 * 818582318469 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) + ((q11EdgeS001G013082F04LogUp - q11EdgeS001G013082F04LogDown) / q11EdgeS001G013082F04LogDown)) = N3.frac (-5874904914666394987451268043390335212637996437147427294094297712494423739608790581379969742091000019888001983522836450411403477692870247240940708658909957782793) (19911731099029125813625518845397306219626202106314476438899319330202890400238044718062195677672697907595566362731227531669922700395455381049760232243200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19911731099029125813625518845397306219626202106314476438899319330202890400238044718062195677672697907595566362731227531669922700395455381049760232243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (194450499013956306773686707474583068551037129944477308973626165334012601564824655449826129664772440503862952761047143863964088871049368955564064768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5874904914666394987451268043390335212637996437147427294094297712494423739608790581379969742091000019888001983522836450411403477692870247240940708658909957782793 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 19911731099029125813625518845397306219626202106314476438899319330202890400238044718062195677672697907595566362731227531669922700395455381049760232243200000000000) * (194450499013956306773686707474583068551037129944477308973626165334012601564824655449826129664772440503862952761047143863964088871049368955564064768000000000000000000000 : Int) = (751324772592700423572171856031066507845164920363456518974858518755431747219100756212184268676709545689257896381385271435427171178134277443401484424723940318964726419519 : Int) * 19911731099029125813625518845397306219626202106314476438899319330202890400238044718062195677672697907595566362731227531669922700395455381049760232243200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) + ((q11EdgeS001G013082F04LogUp - q11EdgeS001G013082F04LogDown) / q11EdgeS001G013082F04LogDown)) + ((q11EdgeS001G013082F04LogK : Rat) * L2.hi)) = N3.frac (751324772592700423572171856031066507845164920363456518974858518755431747219100756212184268676709545689257896381385271435427171178134277443401484424723940318964726419519) (194450499013956306773686707474583068551037129944477308973626165334012601564824655449826129664772440503862952761047143863964088871049368955564064768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1750054491125606760963180367271247616959334169500295780762635488006113414083421899048435166982951964534766574849424294775676799839444320600076582912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248332238169 : Int) * 1750054491125606760963180367271247616959334169500295780762635488006113414083421899048435166982951964534766574849424294775676799839444320600076582912000000000000000000000 ≤ (6761922953230076084389111931422714296122073281087104909825437314897855992927979244836936918975978237247713373353821087210222595632451981581220514958733406287108660309449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538753676134174399753055591511143122849523650613721626272982348801561762256811187334484119584051526119069602510467987459196094345596119739465445839995501428913863655424 rfl
  have hInt115 : (6761922953230076084389111931422714296122073281087104909825437314897855992927979244836936918975978237247713373353821087210222595632451981581220514958733406287108660309449 : Int) * 1099511627776 < ((4248332238169 : Int)+1) * 1750054491125606760963180367271247616959334169500295780762635488006113414083421899048435166982951964534766574849424294775676799839444320600076582912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211300814991432361210124775760104494109810518886574154489653139204551651826610711713951047398900438415696972338956307316480705493848200860611137072004498571086136344575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) + ((q11EdgeS001G013082F04LogK : Rat) * L2.lo))) = N3.frac (4248332238169) 1099511627776 := root129_rdn_cert (4248332238169 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (194450499013956306773686707474583068551037129944477308973626165334012601564824655449826129664772440503862952761047143863964088871049368955564064768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248332238235 : Int)-1) * 194450499013956306773686707474583068551037129944477308973626165334012601564824655449826129664772440503862952761047143863964088871049368955564064768000000000000000000000 < (751324772592700423572171856031066507845164920363456518974858518755431747219100756212184268676709545689257896381385271435427171178134277443401484424723940318964726419519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153867818026572778943553582765730240936696544694900527452690212288454450903561772308835812298696701226837040570568166625755231191207686306548619829582988651847948959743 rfl
  have hInt119 : (751324772592700423572171856031066507845164920363456518974858518755431747219100756212184268676709545689257896381385271435427171178134277443401484424723940318964726419519 : Int) * 1099511627776 ≤ (4248332238235 : Int) * 194450499013956306773686707474583068551037129944477308973626165334012601564824655449826129664772440503862952761047143863964088871049368955564064768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40582680987383527830133124708852827614340585249576781520935953045558150661262883140990317366075739277025912190478977238208857679841682649015444938417011348152051040256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) + ((q11EdgeS001G013082F04LogUp - q11EdgeS001G013082F04LogDown) / q11EdgeS001G013082F04LogDown)) + ((q11EdgeS001G013082F04LogK : Rat) * L2.hi))) = N3.frac (4248332238235) 1099511627776 := root129_rup_cert (4248332238235 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082F04LogPositive.lo = N3.frac (4248332238169) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G013082F04LogPositive.hi = N3.frac (4248332238235) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248332238169 : Int) * 1099511627776 = (4248332238169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) + ((q11EdgeS001G013082F04LogK : Rat) * L2.lo))) = q11EdgeS001G013082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248332238235 : Int) * 1099511627776 = (4248332238235 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082F04LogY * q11EdgeS001G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F04LogY) * q11EdgeS001G013082F04LogP6) / ((1 : Rat) - (q11EdgeS001G013082F04LogY ^ 2))))) + ((q11EdgeS001G013082F04LogUp - q11EdgeS001G013082F04LogDown) / q11EdgeS001G013082F04LogDown)) + ((q11EdgeS001G013082F04LogK : Rat) * L2.hi))) = q11EdgeS001G013082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082F04LogValue : QI := ⟨((4248332238169 : Rat) / 1099511627776), ((4248332238235 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F04LogValue_exact : logI q11EdgeS001G013082F04LogArgument = q11EdgeS001G013082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082F04LogArgument q11EdgeS001G013082F04LogK q11EdgeS001G013082F04LogPositive q11EdgeS001G013082F04LogValue q11EdgeS001G013082F04LogK_exact q11EdgeS001G013082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F04LogArgument = N3.frac (291800141371793986074169488016172508453881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (291800141371793986074169488016172508453881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291800141371793986074169488016172508453880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F04LogPositive.lo = N3.frac (4248332238169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082F04LogPositive.hi = N3.frac (4248332238235) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082F04LogValue.lo = N3.frac (4248332238169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082F04LogValue.hi = N3.frac (4248332238235) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248332238169 : Int) * 1099511627776 = (4248332238169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082F04LogPositive.lo = q11EdgeS001G013082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248332238235 : Int) * 1099511627776 = (4248332238235 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082F04LogPositive.hi = q11EdgeS001G013082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082F04AtanMagnitude : Rat := ((540135341431831869109 : Rat) / 7345359631250000000)
def q11EdgeS001G013082F04AtanReduced : Rat := ((7345359631250000000 : Rat) / 540135341431831869109)
def q11EdgeS001G013082F04AtanRatio : Rat := ((7345359631250000000 : Rat) / 540135341431831869109)
def q11EdgeS001G013082F04AtanDown : Rat := ((7476189489 : Rat) / 549755813888)
def q11EdgeS001G013082F04AtanUp : Rat := ((14952378979 : Rat) / 1099511627776)
def q11EdgeS001G013082F04AtanIndex : Nat := 0
theorem q11EdgeS001G013082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082F04AtanArgument = q11EdgeS001G013082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082F04AtanArgument = N3.frac (540135341431831869109) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (540135341431831869109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540135341431831869109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082F04AtanMagnitude = N3.frac (540135341431831869109) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (540135341431831869109 : Int) * 7345359631250000000 = (540135341431831869109 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082F04AtanArgument = q11EdgeS001G013082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082F04AtanMagnitude = q11EdgeS001G013082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G013082F04AtanMagnitude = N3.frac (540135341431831869109) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (540135341431831869109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532789981800581869108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (540135341431831869109 : Int) = (7345359631250000000 : Int) * 1 * (540135341431831869109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082F04AtanMagnitude) = N3.frac (7345359631250000000) (540135341431831869109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082F04AtanReduced = N3.frac (7345359631250000000) (540135341431831869109) := rfl
  have hInt14 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 540135341431831869109 = (7345359631250000000 : Int) * 540135341431831869109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082F04AtanMagnitude) = q11EdgeS001G013082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082F04AtanIndex_exact : atIdx q11EdgeS001G013082F04AtanReduced = q11EdgeS001G013082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G013082F04AtanReduced = N3.frac (7345359631250000000) (540135341431831869109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (540135341431831869109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540135341431831869108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 540135341431831869109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481372464381831869108 rfl
  have hBridge13 : q11EdgeS001G013082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082F04AtanIndex]
theorem q11EdgeS001G013082F04AtanRatio_exact : (q11EdgeS001G013082F04AtanReduced - (q11EdgeS001G013082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082F04AtanReduced * ((q11EdgeS001G013082F04AtanIndex : Rat) / 4)) = q11EdgeS001G013082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G013082F04AtanReduced = N3.frac (7345359631250000000) (540135341431831869109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 540135341431831869109) * (540135341431831869109 : Int) = (7345359631250000000 : Int) * 540135341431831869109 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082F04AtanReduced - ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (540135341431831869109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 540135341431831869109 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082F04AtanReduced * ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082F04AtanReduced * ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (540135341431831869109 : Int) = (7345359631250000000 : Int) * 540135341431831869109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F04AtanReduced - ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F04AtanReduced * ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (540135341431831869109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082F04AtanRatio = N3.frac (7345359631250000000) (540135341431831869109) := rfl
  have hInt35 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (540135341431831869109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 540135341431831869109 = (7345359631250000000 : Int) * 540135341431831869109 := rfl
  have hBridge38 : ((q11EdgeS001G013082F04AtanReduced - ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F04AtanReduced * ((q11EdgeS001G013082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082F04AtanDown_exact : rdn q11EdgeS001G013082F04AtanRatio = q11EdgeS001G013082F04AtanDown := by
  have hBridge1 : q11EdgeS001G013082F04AtanRatio = N3.frac (7345359631250000000) (540135341431831869109) := rfl
  have hInt2 : 0 < (540135341431831869109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14952378978 : Int) * 540135341431831869109 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255631357904140809398 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((14952378978 : Int)+1) * 540135341431831869109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284503983527691059710 rfl
  have hBridge5 : (rdn q11EdgeS001G013082F04AtanRatio) = N3.frac (14952378978) 1099511627776 := root129_rdn_cert (14952378978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14952378978 : Int) * 549755813888 = (7476189489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082F04AtanRatio) = q11EdgeS001G013082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082F04AtanUp_exact : rup q11EdgeS001G013082F04AtanRatio = q11EdgeS001G013082F04AtanUp := by
  have hBridge1 : q11EdgeS001G013082F04AtanRatio = N3.frac (7345359631250000000) (540135341431831869109) := rfl
  have hInt2 : 0 < (540135341431831869109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14952378979 : Int)-1) * 540135341431831869109 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255631357904140809397 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (14952378979 : Int) * 540135341431831869109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284503983527691059711 rfl
  have hBridge5 : (rup q11EdgeS001G013082F04AtanRatio) = N3.frac (14952378979) 1099511627776 := root129_rup_cert (14952378979 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F04AtanUp = N3.frac (14952378979) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14952378979 : Int) * 1099511627776 = (14952378979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082F04AtanRatio) = q11EdgeS001G013082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082F04AtanH0 : Rat := ((970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G013082F04AtanH1 : Rat := ((3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G013082F04AtanH2 : Rat := ((2125457111633089586007374534601717970112932055096458054874713076903494013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G013082F04AtanH3 : Rat := ((1004637870703155639148303090572119721732582685511 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G013082F04AtanH4 : Rat := ((3324042963256751323711895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G013082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F04AtanP1 : Rat := ((55893409275434081121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G013082F04AtanP2 : Rat := ((3124073200431180573134396020969608616641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G013082F04AtanP3 : Rat := ((174615101998115183442559090926525417854922415960517784534561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G013082F04AtanP4 : Rat := ((9759833361652319345965529901244090823153698250670470909594653207104473702122881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G013082F04AtanP5 : Rat := ((545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G013082F04AtanP6 : Rat := ((30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G013082F04AtanH6_exact : hsum (-q11EdgeS001G013082F04AtanDown ^ 2) 6 0 = q11EdgeS001G013082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge8 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (-55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082F04AtanH5_exact : hsum (-q11EdgeS001G013082F04AtanDown ^ 2) 5 1 = q11EdgeS001G013082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge8 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (-55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-55893409275434081121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH6)) = q11EdgeS001G013082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F04AtanDown ^ 2) 5 0 q11EdgeS001G013082F04AtanH6 q11EdgeS001G013082F04AtanH5 q11EdgeS001G013082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9491d8da652bf3a9 : q11EdgeS001G013082F04AtanH4 = N3.frac (3324042963256751323711895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanH4_exact : hsum (-q11EdgeS001G013082F04AtanDown ^ 2) 4 2 = q11EdgeS001G013082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge8 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (-55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F04AtanH4 = N3.frac (3324042963256751323711895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9491d8da652bf3a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-55893409275434081121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-55893409275434081121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH5) = N3.frac (-55893409275434081121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-55893409275434081121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324042963256751323711895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH5)) = N3.frac (3324042963256751323711895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324042963256751323711895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324042963256751323711895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH5)) = q11EdgeS001G013082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F04AtanDown ^ 2) 4 1 q11EdgeS001G013082F04AtanH5 q11EdgeS001G013082F04AtanH4 q11EdgeS001G013082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_983addffb70a46bc : q11EdgeS001G013082F04AtanH3 = N3.frac (1004637870703155639148303090572119721732582685511) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanH3_exact : hsum (-q11EdgeS001G013082F04AtanDown ^ 2) 3 3 = q11EdgeS001G013082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge8 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (-55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F04AtanH3 = N3.frac (1004637870703155639148303090572119721732582685511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_983addffb70a46bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F04AtanH4 = N3.frac (3324042963256751323711895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9491d8da652bf3a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-55893409275434081121 : Int) * (3324042963256751323711895 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-20643565977159588104318845760693468695848255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH4) = N3.frac (-20643565977159588104318845760693468695848255) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-20643565977159588104318845760693468695848255 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004637870703155639148303090572119721732582685511 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH4)) = N3.frac (1004637870703155639148303090572119721732582685511) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004637870703155639148303090572119721732582685511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004637870703155639148303090572119721732582685511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH4)) = q11EdgeS001G013082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F04AtanDown ^ 2) 3 2 q11EdgeS001G013082F04AtanH4 q11EdgeS001G013082F04AtanH3 q11EdgeS001G013082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e24ab0a20a47cc0 : q11EdgeS001G013082F04AtanH2 = N3.frac (2125457111633089586007374534601717970112932055096458054874713076903494013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanH2_exact : hsum (-q11EdgeS001G013082F04AtanDown ^ 2) 2 4 = q11EdgeS001G013082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge8 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (-55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F04AtanH2 = N3.frac (2125457111633089586007374534601717970112932055096458054874713076903494013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8e24ab0a20a47cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F04AtanH3 = N3.frac (1004637870703155639148303090572119721732582685511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_983addffb70a46bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-55893409275434081121 : Int) * (1004637870703155639148303090572119721732582685511 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-56152635680812104506054195921173848401901666404200823068876805337831 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH3) = N3.frac (-56152635680812104506054195921173848401901666404200823068876805337831) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-56152635680812104506054195921173848401901666404200823068876805337831 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125457111633089586007374534601717970112932055096458054874713076903494013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH3)) = N3.frac (2125457111633089586007374534601717970112932055096458054874713076903494013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125457111633089586007374534601717970112932055096458054874713076903494013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125457111633089586007374534601717970112932055096458054874713076903494013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH3)) = q11EdgeS001G013082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F04AtanDown ^ 2) 2 3 q11EdgeS001G013082F04AtanH3 q11EdgeS001G013082F04AtanH2 q11EdgeS001G013082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e44f4a5396af13b1 : q11EdgeS001G013082F04AtanH1 = N3.frac (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanH1_exact : hsum (-q11EdgeS001G013082F04AtanDown ^ 2) 1 5 = q11EdgeS001G013082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge8 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (-55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F04AtanH1 = N3.frac (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e44f4a5396af13b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F04AtanH2 = N3.frac (2125457111633089586007374534601717970112932055096458054874713076903494013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8e24ab0a20a47cc0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-55893409275434081121 : Int) * (2125457111633089586007374534601717970112932055096458054874713076903494013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-118799044237890260669105611698893978673891096350765645707055851131151035513096798464979828573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH2) = N3.frac (-118799044237890260669105611698893978673891096350765645707055851131151035513096798464979828573) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-118799044237890260669105611698893978673891096350765645707055851131151035513096798464979828573 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH2)) = N3.frac (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH2)) = q11EdgeS001G013082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F04AtanDown ^ 2) 1 4 q11EdgeS001G013082F04AtanH2 q11EdgeS001G013082F04AtanH1 q11EdgeS001G013082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6a5acb7a9c38d65 : q11EdgeS001G013082F04AtanH0 = N3.frac (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanH0_exact : hsum (-q11EdgeS001G013082F04AtanDown ^ 2) 0 6 = q11EdgeS001G013082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge8 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (-55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F04AtanH0 = N3.frac (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6a5acb7a9c38d65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F04AtanH1 = N3.frac (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e44f4a5396af13b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-55893409275434081121 : Int) * (3211967856107717507819880795958956302915701924786382532866046875460491681368252161787575386571241 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-59842611320322405919418271674264163620901479842650069772068742458949842869995682563485324134580712081778375879880387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH1) = N3.frac (-59842611320322405919418271674264163620901479842650069772068742458949842869995682563485324134580712081778375879880387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-59842611320322405919418271674264163620901479842650069772068742458949842869995682563485324134580712081778375879880387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH1)) = N3.frac (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F04AtanDown ^ 2)) * q11EdgeS001G013082F04AtanH1)) = q11EdgeS001G013082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F04AtanDown ^ 2) 0 5 q11EdgeS001G013082F04AtanH1 q11EdgeS001G013082F04AtanH0 q11EdgeS001G013082F04AtanH1_exact hBridge33
theorem q11EdgeS001G013082F04AtanP0_exact : (q11EdgeS001G013082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ba575accf0de76d5 : q11EdgeS001G013082F04AtanP1 = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanP1_exact : (q11EdgeS001G013082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G013082F04AtanP1 = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba575accf0de76d5
  have hBridge2 : q11EdgeS001G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge10 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (55893409275434081121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04AtanP0 * (q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55893409275434081121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (55893409275434081121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F04AtanP0 * (q11EdgeS001G013082F04AtanDown ^ 2)) = q11EdgeS001G013082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04AtanDown ^ 2) 0 q11EdgeS001G013082F04AtanP0 q11EdgeS001G013082F04AtanP1 q11EdgeS001G013082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a390f3cbf922c70 : q11EdgeS001G013082F04AtanP2 = N3.frac (3124073200431180573134396020969608616641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanP2_exact : (q11EdgeS001G013082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G013082F04AtanP2 = N3.frac (3124073200431180573134396020969608616641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a390f3cbf922c70
  have hBridge2 : q11EdgeS001G013082F04AtanP1 = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba575accf0de76d5
  have hBridge3 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge10 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55893409275434081121 : Int) * (55893409275434081121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3124073200431180573134396020969608616641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04AtanP1 * (q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (3124073200431180573134396020969608616641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3124073200431180573134396020969608616641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3124073200431180573134396020969608616641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F04AtanP1 * (q11EdgeS001G013082F04AtanDown ^ 2)) = q11EdgeS001G013082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04AtanDown ^ 2) 1 q11EdgeS001G013082F04AtanP1 q11EdgeS001G013082F04AtanP2 q11EdgeS001G013082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb928ca980365066 : q11EdgeS001G013082F04AtanP3 = N3.frac (174615101998115183442559090926525417854922415960517784534561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanP3_exact : (q11EdgeS001G013082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G013082F04AtanP3 = N3.frac (174615101998115183442559090926525417854922415960517784534561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb928ca980365066
  have hBridge2 : q11EdgeS001G013082F04AtanP2 = N3.frac (3124073200431180573134396020969608616641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a390f3cbf922c70
  have hBridge3 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge10 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3124073200431180573134396020969608616641 : Int) * (55893409275434081121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (174615101998115183442559090926525417854922415960517784534561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04AtanP2 * (q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (174615101998115183442559090926525417854922415960517784534561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174615101998115183442559090926525417854922415960517784534561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (174615101998115183442559090926525417854922415960517784534561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F04AtanP2 * (q11EdgeS001G013082F04AtanDown ^ 2)) = q11EdgeS001G013082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04AtanDown ^ 2) 2 q11EdgeS001G013082F04AtanP2 q11EdgeS001G013082F04AtanP3 q11EdgeS001G013082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9fc9279ea87a6129 : q11EdgeS001G013082F04AtanP4 = N3.frac (9759833361652319345965529901244090823153698250670470909594653207104473702122881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanP4_exact : (q11EdgeS001G013082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G013082F04AtanP4 = N3.frac (9759833361652319345965529901244090823153698250670470909594653207104473702122881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9fc9279ea87a6129
  have hBridge2 : q11EdgeS001G013082F04AtanP3 = N3.frac (174615101998115183442559090926525417854922415960517784534561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb928ca980365066
  have hBridge3 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge10 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174615101998115183442559090926525417854922415960517784534561 : Int) * (55893409275434081121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9759833361652319345965529901244090823153698250670470909594653207104473702122881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04AtanP3 * (q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (9759833361652319345965529901244090823153698250670470909594653207104473702122881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9759833361652319345965529901244090823153698250670470909594653207104473702122881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9759833361652319345965529901244090823153698250670470909594653207104473702122881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F04AtanP3 * (q11EdgeS001G013082F04AtanDown ^ 2)) = q11EdgeS001G013082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04AtanDown ^ 2) 3 q11EdgeS001G013082F04AtanP3 q11EdgeS001G013082F04AtanP4 q11EdgeS001G013082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c6dc768f4d2d03a8 : q11EdgeS001G013082F04AtanP5 = N3.frac (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanP5_exact : (q11EdgeS001G013082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G013082F04AtanP5 = N3.frac (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c6dc768f4d2d03a8
  have hBridge2 : q11EdgeS001G013082F04AtanP4 = N3.frac (9759833361652319345965529901244090823153698250670470909594653207104473702122881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9fc9279ea87a6129
  have hBridge3 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge10 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9759833361652319345965529901244090823153698250670470909594653207104473702122881 : Int) * (55893409275434081121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04AtanP4 * (q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F04AtanP4 * (q11EdgeS001G013082F04AtanDown ^ 2)) = q11EdgeS001G013082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04AtanDown ^ 2) 4 q11EdgeS001G013082F04AtanP4 q11EdgeS001G013082F04AtanP5 q11EdgeS001G013082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d8bc254874da2b8 : q11EdgeS001G013082F04AtanP6 = N3.frac (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanP6_exact : (q11EdgeS001G013082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G013082F04AtanP6 = N3.frac (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d8bc254874da2b8
  have hBridge2 : q11EdgeS001G013082F04AtanP5 = N3.frac (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c6dc768f4d2d03a8
  have hBridge3 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7476189489 : Int) * (7476189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55893409275434081121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F04AtanDown ^ 2) = (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanDown) := pow_two q11EdgeS001G013082F04AtanDown
  have hBridge10 : (q11EdgeS001G013082F04AtanDown ^ 2) = N3.frac (55893409275434081121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (545510360542868734863450920006433004100692356793716543798902253070416423035974779183853795264229601 : Int) * (55893409275434081121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F04AtanP5 * (q11EdgeS001G013082F04AtanDown ^ 2)) = N3.frac (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F04AtanP5 * (q11EdgeS001G013082F04AtanDown ^ 2)) = q11EdgeS001G013082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F04AtanDown ^ 2) 5 q11EdgeS001G013082F04AtanP5 q11EdgeS001G013082F04AtanP6 q11EdgeS001G013082F04AtanP5_exact hBridge19
def q11EdgeS001G013082F04AtanSeries : QI := ⟨((28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Rat) / (5005 * 2 ^ 507)), ((28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G013082F04AtanShifted : QI := ⟨((28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Rat) / (5005 * 2 ^ 507)), ((28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G013082F04AtanPositive : QI := ⟨((62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G013082F04AtanValue : QI := ⟨((214019671105 : Rat) / 137438953472), ((856078684421 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7f9c030599a6179a : q11EdgeS001G013082F04AtanSeries.lo = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8360aee72a304197 : q11EdgeS001G013082F04AtanSeries.hi = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanSeries_exact : atser q11EdgeS001G013082F04AtanRatio = q11EdgeS001G013082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082F04AtanRatio q11EdgeS001G013082F04AtanDown q11EdgeS001G013082F04AtanUp q11EdgeS001G013082F04AtanH0 q11EdgeS001G013082F04AtanP6 q11EdgeS001G013082F04AtanSeries
    q11EdgeS001G013082F04AtanDown_exact q11EdgeS001G013082F04AtanUp_exact q11EdgeS001G013082F04AtanH0_exact q11EdgeS001G013082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F04AtanDown = N3.frac (7476189489) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082F04AtanUp = N3.frac (14952378979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082F04AtanH0 = N3.frac (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6a5acb7a9c38d65
  have hBridge7 : q11EdgeS001G013082F04AtanP6 = N3.frac (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d8bc254874da2b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7476189489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7476189489 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7476189489 : Int) * (970805590067839645384636129795864379993543874144425955828473880738155634606821273782684035196229740677393535305280065853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (7257926548327625553762103995669480993377234599738896198903614714085638716693641854755693654142158839681525288565885234531426419117 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanH0) = N3.frac (7257926548327625553762103995669480993377234599738896198903614714085638716693641854755693654142158839681525288565885234531426419117) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7476189489 : Int) * (30490433845812169129145886139780224088352624974766951666003655369672883616013508434349156805941496576811350551403462721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (227952261033110785511610757505815696099406502161911574269947566910326821858360503838894012668592629456486500128296922192943539569 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanP6) = N3.frac (227952261033110785511610757505815696099406502161911574269947566910326821858360503838894012668592629456486500128296922192943539569) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (227952261033110785511610757505815696099406502161911574269947566910326821858360503838894012668592629456486500128296922192943539569 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (227952261033110785511610757505815696099406502161911574269947566910326821858360503838894012668592629456486500128296922192943539569 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanP6) / (13 : Rat)) = N3.frac (227952261033110785511610757505815696099406502161911574269947566910326821858360503838894012668592629456486500128296922192943539569) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7257926548327625553762103995669480993377234599738896198903614714085638716693641854755693654142158839681525288565885234531426419117 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (227952261033110785511610757505815696099406502161911574269947566910326821858360503838894012668592629456486500128296922192943539569 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanH0) - ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanP6) / (13 : Rat))) = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7257926548327625553762103995669480993377234599738896198903614714085638716693641854755693654142158839681525288565885234531426419117 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (227952261033110785511610757505815696099406502161911574269947566910326821858360503838894012668592629456486500128296922192943539569 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28516458103704191423997545719502359569974125193531839020511427385538755439877645542334592571584429728102509201185910155476537070938368732553197615751925489 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanH0) + ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanP6) / (13 : Rat))) = N3.frac (28516458103704191423997545719502359569974125193531839020511427385538755439877645542334592571584429728102509201185910155476537070938368732553197615751925489) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14952378979 : Int) * 549755813888 - (7476189489 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G013082F04AtanUp - q11EdgeS001G013082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((28516458103704191423997545719502359569974125193531839020511427385538755439877645542334592571584429728102509201185910155476537070938368732553197615751925489 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanH0) + ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F04AtanUp - q11EdgeS001G013082F04AtanDown)) = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082F04AtanSeries.lo = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f9c030599a6179a
  have hBridge52 : q11EdgeS001G013082F04AtanSeries.hi = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8360aee72a304197
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanH0) - ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanP6) / (13 : Rat))) = q11EdgeS001G013082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanH0) + ((q11EdgeS001G013082F04AtanDown * q11EdgeS001G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F04AtanUp - q11EdgeS001G013082F04AtanDown)) = q11EdgeS001G013082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_42dbcc678fcf9f9f : q11EdgeS001G013082F04AtanShifted.lo = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_657eba98bee7dd7a : q11EdgeS001G013082F04AtanShifted.hi = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanShifted_exact : atanS q11EdgeS001G013082F04AtanReduced = q11EdgeS001G013082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082F04AtanReduced q11EdgeS001G013082F04AtanRatio q11EdgeS001G013082F04AtanIndex q11EdgeS001G013082F04AtanSeries q11EdgeS001G013082F04AtanShifted
    q11EdgeS001G013082F04AtanIndex_exact q11EdgeS001G013082F04AtanRatio_exact q11EdgeS001G013082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F04AtanSeries.lo = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f9c030599a6179a
  have hBridge5 : q11EdgeS001G013082F04AtanSeries.hi = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8360aee72a304197
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082F04AtanSeries.lo) = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082F04AtanSeries.hi) = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082F04AtanShifted.lo = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42dbcc678fcf9f9f
  have hBridge17 : q11EdgeS001G013082F04AtanShifted.hi = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_657eba98bee7dd7a
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082F04AtanSeries.lo) = q11EdgeS001G013082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082F04AtanSeries.hi) = q11EdgeS001G013082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3e6e38875abe44b4 : q11EdgeS001G013082F04AtanPositive.lo = N3.frac (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32566b8a9ea3ad32 : q11EdgeS001G013082F04AtanPositive.hi = N3.frac (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F04AtanPositive_exact : atanP q11EdgeS001G013082F04AtanMagnitude = q11EdgeS001G013082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082F04AtanMagnitude q11EdgeS001G013082F04AtanReduced q11EdgeS001G013082F04AtanShifted q11EdgeS001G013082F04AtanPositive
    q11EdgeS001G013082F04AtanReduced_exact q11EdgeS001G013082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F04AtanMagnitude = N3.frac (540135341431831869109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (540135341431831869109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532789981800581869108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082F04AtanShifted.lo = N3.frac (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42dbcc678fcf9f9f
  have hBridge24 : q11EdgeS001G013082F04AtanShifted.hi = N3.frac (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_657eba98bee7dd7a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (28516458105611460893520438922391140592327005730674384638680150604539009417285480692822010409560764206353580650850819065420707010829935763592606535180390129 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F04AtanShifted.hi) = N3.frac (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (28516458103704191423997370196261364074669281253248559542425430842532090767965457682708071619931598790514553252796155339151855576333269943923109049226457359 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F04AtanShifted.lo) = N3.frac (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082F04AtanPositive.lo = N3.frac (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e6e38875abe44b4
  have hBridge46 : q11EdgeS001G013082F04AtanPositive.hi = N3.frac (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32566b8a9ea3ad32
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F04AtanShifted.hi) = q11EdgeS001G013082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F04AtanShifted.lo) = q11EdgeS001G013082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082F04AtanValue_exact : atanI q11EdgeS001G013082F04AtanArgument = q11EdgeS001G013082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082F04AtanArgument q11EdgeS001G013082F04AtanMagnitude q11EdgeS001G013082F04AtanPositive q11EdgeS001G013082F04AtanValue
    q11EdgeS001G013082F04AtanMagnitude_exact q11EdgeS001G013082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F04AtanArgument = N3.frac (540135341431831869109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (540135341431831869109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540135341431831869109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F04AtanPositive.lo = N3.frac (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e6e38875abe44b4
  have hBridge10 : q11EdgeS001G013082F04AtanPositive.hi = N3.frac (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32566b8a9ea3ad32
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1712157368840 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33364184667458043930776579620301314651946617503378199478573428013965405256707584414101649836485229068773138863278767666423340638727797078556984109020851749133473697234944 rfl
  have hInt13 : (62285337001967817777683927521951865640298485120681755346400451708264030610404223948804256692186586447918709885108936287045599688828760062850866040793532514238698105827219 : Int) * 1099511627776 < ((1712157368840 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6634155158030701331469549365592566590349020778959542883154778278322557758442308523375808200846680859303491639793591111411455184055787863415450658031948250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G013082F04AtanPositive.lo) = N3.frac (1712157368840) 1099511627776 := root129_rdn_cert (1712157368840 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1712157368842 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33364184887354923569239271860297001838651406279222789234358915187988744723253680332701745562319629409215562093960907570655976831104563572824093041282823023354471207927807 rfl
  have hInt17 : (62285337002004196056034917693791440418963722046079704387779141809198861538882329530476915127364820909703856944698188757490366146598040806242403176911881834860730689818733 : Int) * 1099511627776 ≤ (1712157368842 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6634154938133821693006857125596879403644232003114953127369291104299218291896212604775712475012280518861068409111451207178818991679021369148341725769976976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G013082F04AtanPositive.hi) = N3.frac (1712157368842) 1099511627776 := root129_rup_cert (1712157368842 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082F04AtanValue.lo = N3.frac (214019671105) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G013082F04AtanValue.hi = N3.frac (856078684421) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712157368840 : Int) * 137438953472 = (214019671105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082F04AtanPositive.lo) = q11EdgeS001G013082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712157368842 : Int) * 549755813888 = (856078684421 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082F04AtanPositive.hi) = q11EdgeS001G013082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082F04 : EV := ⟨⟨((1808243129367 : Rat) / 274877906944), ((7232972517697 : Rat) / 1099511627776)⟩, ⟨((4248332238169 : Rat) / 2199023255552), ((4248332238235 : Rat) / 2199023255552)⟩, ⟨((214019671105 : Rat) / 137438953472), ((856078684421 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G013082F04AtU_exact : edge q11EdgeS001G013082F04U q11EdgeS001G013082Y = q11EdgeS001G013082F04 := by
  refine q11Edge082_exact q11EdgeS001G013082F04U q11EdgeS001G013082Y q11EdgeS001G013082F04LogArgument q11EdgeS001G013082F04AtanArgument q11EdgeS001G013082F04LogValue q11EdgeS001G013082F04AtanValue q11EdgeS001G013082F04
    q11EdgeS001G013082F04LogArgument_exact q11EdgeS001G013082F04AtanArgument_exact q11EdgeS001G013082F04LogValue_exact q11EdgeS001G013082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F04U = N3.frac (540135341431831869109) (78256693740363205000) := rfl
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
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (540135341431831869109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540135341431831869109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082F04LogValue.lo = N3.frac (4248332238169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082F04LogValue.hi = N3.frac (4248332238235) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248332238169 : Int) * (2199023255552 : Int) = (4248332238169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.lo) = N3.frac (4248332238169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248332238235 : Int) * (2199023255552 : Int) = (4248332238235 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.hi) = N3.frac (4248332238235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082F04AtanValue.lo = N3.frac (214019671105) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G013082F04AtanValue.hi = N3.frac (856078684421) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248332238169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049308982617 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049308982617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (540135341431831869109 : Int) * (2049308982617 : Int) * (172088289437669314886012764160000 : Int) = (1106904207025153295742362300278253 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.lo) - (1 : Rat))) = N3.frac (1106904207025153295742362300278253) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134443976123179152254697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (214019671105 : Int) * (134443976123179152254697472 : Int) = (19650643155350863500390625 : Int) * 15651338748072641 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.lo) = N3.frac (19650643155350863500390625) (134443976123179152254697472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134443976123179152254697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1106904207025153295742362300278253 : Int) * 134443976123179152254697472 + (19650643155350863500390625 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (1132057030264002401022862300278253 : Int) * 172088289437669314886012764160000 * 134443976123179152254697472 := rfl
  have hBridge57 : ((q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.lo)) = N3.frac (1132057030264002401022862300278253) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248332238235 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049308982683 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049308982683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (540135341431831869109 : Int) * (2049308982683 : Int) * (172088289437669314886012764160000 : Int) = (1106904207060802228276863203639447 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.hi) - (1 : Rat))) = N3.frac (1106904207060802228276863203639447) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (856078684421 : Int) * (537775904492716609018789888 : Int) = (78602572621495270996953125 : Int) * 15651338748072641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.hi) = N3.frac (78602572621495270996953125) (537775904492716609018789888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1106904207060802228276863203639447 : Int) * 537775904492716609018789888 + (78602572621495270996953125 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (1132057030299680714995888203639447 : Int) * 172088289437669314886012764160000 * 537775904492716609018789888 := rfl
  have hBridge77 : ((q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.hi)) = N3.frac (1132057030299680714995888203639447) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7232972517468 : Int) * 172088289437669314886012764160000 ≤ (1132057030264002401022862300278253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96916403841104922509089416675328 rfl
  have hInt80 : (1132057030264002401022862300278253 : Int) * 1099511627776 < ((7232972517468 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75171885596564392376923347484671 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.lo))) = N3.frac (7232972517468) 1099511627776 := root129_rdn_cert (7232972517468 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7232972517697 : Int)-1) * 172088289437669314886012764160000 < (1132057030299680714995888203639447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89507484837417889377463799119871 rfl
  have hInt84 : (1132057030299680714995888203639447 : Int) * 1099511627776 ≤ (7232972517697 : Int) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82580804600251425508548965040128 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.hi))) = N3.frac (7232972517697) 1099511627776 := root129_rup_cert (7232972517697 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082F04.g.lo = N3.frac (1808243129367) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7232972517468 : Int) * 274877906944 = (1808243129367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.lo))) = q11EdgeS001G013082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082F04.g.hi = N3.frac (7232972517697) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7232972517697 : Int) * 1099511627776 = (7232972517697 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F04AtanValue.hi))) = q11EdgeS001G013082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082F04.l.lo = N3.frac (4248332238169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248332238169 : Int) * 2199023255552 = (4248332238169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.lo) = q11EdgeS001G013082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082F04.l.hi = N3.frac (4248332238235) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248332238235 : Int) * 2199023255552 = (4248332238235 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F04LogValue.hi) = q11EdgeS001G013082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082F04.a.lo = N3.frac (214019671105) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214019671105 : Int) * 137438953472 = (214019671105 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G013082F04AtanValue.lo = q11EdgeS001G013082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082F04.a.hi = N3.frac (856078684421) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856078684421 : Int) * 549755813888 = (856078684421 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G013082F04AtanValue.hi = q11EdgeS001G013082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082F04_exact : edge (q11EdgeS001G013082X + frequencyEdge 4) q11EdgeS001G013082Y = q11EdgeS001G013082F04 := by
  rw [q11EdgeS001G013082F04U_exact]
  exact q11EdgeS001G013082F04AtU_exact

end Li2Lean.P0.Q11Data
end
