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
def q11EdgeS001G013082P00U : Rat := ((168416046165106645359 : Rat) / 78256693740363205000)
def q11EdgeS001G013082P00LogArgument : Rat := ((28417918913999729922610827869702596238881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082P00AtanArgument : Rat := ((168416046165106645359 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082P00U_exact : q11EdgeS001G013082X - pinnedEdge 0 = q11EdgeS001G013082P00U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (8 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (168416046165106645359 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 0) = N3.frac (168416046165106645359) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P00U = N3.frac (168416046165106645359) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168416046165106645359 : Int) * 78256693740363205000 = (168416046165106645359 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 0) = q11EdgeS001G013082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P00LogArgument_exact : q11EdgeS001G013082P00U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P00LogArgument := by
  have hBridge1 : q11EdgeS001G013082P00U = N3.frac (168416046165106645359) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168416046165106645359 : Int) * (168416046165106645359 : Int) * (6124110115173001632499805317872025000000 : Int) = (28363964605887332786634265369702596238881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082P00U * q11EdgeS001G013082P00U) = N3.frac (28363964605887332786634265369702596238881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00U ^ 2) = (q11EdgeS001G013082P00U * q11EdgeS001G013082P00U) := pow_two q11EdgeS001G013082P00U
  have hBridge8 : (q11EdgeS001G013082P00U ^ 2) = N3.frac (28363964605887332786634265369702596238881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28363964605887332786634265369702596238881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (28417918913999729922610827869702596238881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P00U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (28417918913999729922610827869702596238881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P00LogArgument = N3.frac (28417918913999729922610827869702596238881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28417918913999729922610827869702596238881 : Int) * 6124110115173001632499805317872025000000 = (28417918913999729922610827869702596238881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082P00U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P00AtanArgument_exact : q11EdgeS001G013082P00U / q11EdgeS001G013082Y = q11EdgeS001G013082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P00U = N3.frac (168416046165106645359) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168416046165106645359 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (168416046165106645359 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P00U / q11EdgeS001G013082Y) = N3.frac (168416046165106645359) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P00AtanArgument = N3.frac (168416046165106645359) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168416046165106645359 : Int) * 7345359631250000000 = (168416046165106645359 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082P00U / q11EdgeS001G013082Y) = q11EdgeS001G013082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P00LogK : Int := 2
def q11EdgeS001G013082P00LogDown : Rat := ((159440676357 : Rat) / 137438953472)
def q11EdgeS001G013082P00LogUp : Rat := ((1275525410857 : Rat) / 1099511627776)
def q11EdgeS001G013082P00LogY : Rat := ((22001722885 : Rat) / 296879629829)
theorem q11EdgeS001G013082P00LogK_exact : logRed q11EdgeS001G013082P00LogArgument = q11EdgeS001G013082P00LogK := by
  have hBridge1 : q11EdgeS001G013082P00LogArgument = N3.frac (28417918913999729922610827869702596238881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2294006221845331348514885510204900903521 : Int) * 28417918913999729922610827869702596238881 + (-10644956013951409393304962793462464960530 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P00LogArgument.num = (28417918913999729922610827869702596238881 : Int) ∧ q11EdgeS001G013082P00LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (2294006221845331348514885510204900903521) (-10644956013951409393304962793462464960530) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28417918913999729922610827869702596238881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28417918913999729922610827869702596238881 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28417918913999729922610827869702596238881 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28417918913999729922610827869702596238881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (28417918913999729922610827869702596238881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P00LogArgument / pow2z (2 : Int)) = N3.frac (28417918913999729922610827869702596238881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24496440460692006529999221271488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24496440460692006529999221271488099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28417918913999729922610827869702596238881 : Int) * 3 ≤ (4 : Int) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12732005100768836352164401476844611283357 rfl
  have hBridge42 : (q11EdgeS001G013082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24496440460692006529999221271488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24496440460692006529999221271488099999999 rfl
  have hInt45 : (2 : Int) * 24496440460692006529999221271488100000000 ≤ (28417918913999729922610827869702596238881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36260875820615176707834041066131588716643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28417918913999729922610827869702596238881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G013082P00LogDown_exact : rdn (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK) = q11EdgeS001G013082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogArgument = N3.frac (28417918913999729922610827869702596238881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28417918913999729922610827869702596238881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (28417918913999729922610827869702596238881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK) = N3.frac (28417918913999729922610827869702596238881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24496440460692006529999221271488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275525410856 : Int) * 24496440460692006529999221271488100000000 ≤ (28417918913999729922610827869702596238881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4507654781914257104734552610530050758656 rfl
  have hInt18 : (28417918913999729922610827869702596238881 : Int) * 1099511627776 < ((1275525410856 : Int)+1) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19988785678777749425264668660958049241343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK)) = N3.frac (1275525410856) 1099511627776 := root129_rdn_cert (1275525410856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P00LogDown = N3.frac (159440676357) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275525410856 : Int) * 137438953472 = (159440676357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK)) = q11EdgeS001G013082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P00LogUp_exact : rup (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK) = q11EdgeS001G013082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogArgument = N3.frac (28417918913999729922610827869702596238881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28417918913999729922610827869702596238881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (28417918913999729922610827869702596238881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK) = N3.frac (28417918913999729922610827869702596238881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24496440460692006529999221271488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275525410857 : Int)-1) * 24496440460692006529999221271488100000000 < (28417918913999729922610827869702596238881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4507654781914257104734552610530050758655 rfl
  have hInt18 : (28417918913999729922610827869702596238881 : Int) * 1099511627776 ≤ (1275525410857 : Int) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19988785678777749425264668660958049241344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK)) = N3.frac (1275525410857) 1099511627776 := root129_rup_cert (1275525410857 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P00LogUp = N3.frac (1275525410857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275525410857 : Int) * 1099511627776 = (1275525410857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P00LogArgument / pow2z q11EdgeS001G013082P00LogK)) = q11EdgeS001G013082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P00LogY_exact : logCoordinate q11EdgeS001G013082P00LogDown = q11EdgeS001G013082P00LogY := by
  have hBridge1 : q11EdgeS001G013082P00LogDown = N3.frac (159440676357) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((159440676357 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (22001722885 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P00LogDown - (1 : Rat)) = N3.frac (22001722885) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((159440676357 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (296879629829 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P00LogDown + (1 : Rat)) = N3.frac (296879629829) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22001722885 : Int) * 137438953472 * (296879629829 : Int) = (22001722885 : Int) * 137438953472 * (296879629829 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P00LogDown - (1 : Rat)) / (q11EdgeS001G013082P00LogDown + (1 : Rat))) = N3.frac (22001722885) (296879629829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P00LogDown = ((q11EdgeS001G013082P00LogDown - (1 : Rat)) / (q11EdgeS001G013082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P00LogDown = N3.frac (22001722885) (296879629829) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt23 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22001722885 : Int) * 296879629829 = (22001722885 : Int) * 296879629829 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P00LogDown = q11EdgeS001G013082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P00LogH0 : Rat := ((3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268 : Rat) / 3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293)
def q11EdgeS001G013082P00LogH1 : Rat := ((13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151 : Rat) / 41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773)
def q11EdgeS001G013082P00LogH2 : Rat := ((476346901078556776424496002769403448807694255464297336296634891920056928 : Rat) / 2372387559246253803248714769871600285524301637967077139380893878451565265)
def q11EdgeS001G013082P00LogH3 : Rat := ((772353912772469946062741637849619049955963342719 : Rat) / 5383377486451063091047339259929073868950190044133)
def q11EdgeS001G013082P00LogH4 : Rat := ((973869342970619726770676 : Rat) / 8725613946133002590354859)
def q11EdgeS001G013082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P00LogP1 : Rat := ((484075809908332723225 : Rat) / 88137514607404066569241)
def q11EdgeS001G013082P00LogP2 : Rat := ((234329389738408277497698264131344454400625 : Rat) / 7768221481170365210746521298598952191847316081)
def q11EdgeS001G013082P00LogP3 : Rat := ((113433189122945338014735543923642001949425604326846541392015625 : Rat) / 684671734270203117820696903281847124249437702155000617425943399264521)
def q11EdgeS001G013082P00LogP4 : Rat := ((54910262895174842542402950557634888110411117590544657845937811731797859928000390625 : Rat) / 60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561)
def q11EdgeS001G013082P00LogP5 : Rat := ((26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625 : Rat) / 5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201)
def q11EdgeS001G013082P00LogP6 : Rat := ((12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625 : Rat) / 468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441)
theorem q11EdgeS001G013082P00LogH6_exact : hsum (q11EdgeS001G013082P00LogY ^ 2) 6 0 = q11EdgeS001G013082P00LogH6 := by
  have hBridge1 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt2 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge6 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge8 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P00LogH5_exact : hsum (q11EdgeS001G013082P00LogY ^ 2) 5 1 = q11EdgeS001G013082P00LogH5 := by
  have hBridge1 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt2 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge6 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge8 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (484075809908332723225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88137514607404066569241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH6)) = q11EdgeS001G013082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 5 0 q11EdgeS001G013082P00LogH6 q11EdgeS001G013082P00LogH5 q11EdgeS001G013082P00LogH6_exact hBridge32
theorem q11EdgeS001G013082P00LogH4_exact : hsum (q11EdgeS001G013082P00LogY ^ 2) 4 2 = q11EdgeS001G013082P00LogH4 := by
  have hBridge1 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt2 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge6 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge8 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogH4 = N3.frac (973869342970619726770676) (8725613946133002590354859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (969512660681444732261651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (484075809908332723225 : Int) * (1 : Int) * (969512660681444732261651 : Int) = (484075809908332723225 : Int) * 88137514607404066569241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH5) = N3.frac (484075809908332723225) (969512660681444732261651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (969512660681444732261651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8725613946133002590354859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 969512660681444732261651 + (484075809908332723225 : Int) * 9) * (8725613946133002590354859 : Int) = (973869342970619726770676 : Int) * 9 * 969512660681444732261651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH5)) = N3.frac (973869342970619726770676) (8725613946133002590354859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8725613946133002590354859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8725613946133002590354859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (973869342970619726770676 : Int) * 8725613946133002590354859 = (973869342970619726770676 : Int) * 8725613946133002590354859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH5)) = q11EdgeS001G013082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 4 1 q11EdgeS001G013082P00LogH5 q11EdgeS001G013082P00LogH4 q11EdgeS001G013082P00LogH5_exact hBridge32
theorem q11EdgeS001G013082P00LogH3_exact : hsum (q11EdgeS001G013082P00LogY ^ 2) 3 3 = q11EdgeS001G013082P00LogH3 := by
  have hBridge1 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt2 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge6 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge8 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogH3 = N3.frac (772353912772469946062741637849619049955963342719) (5383377486451063091047339259929073868950190044133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P00LogH4 = N3.frac (973869342970619726770676) (8725613946133002590354859) := rfl
  have hInt19 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8725613946133002590354859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (769053926635866155863905608561296266992884292019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (484075809908332723225 : Int) * (973869342970619726770676 : Int) * (769053926635866155863905608561296266992884292019 : Int) = (471426590943398599833718469760397566154150100 : Int) * 88137514607404066569241 * 8725613946133002590354859 := rfl
  have hBridge23 : ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH4) = N3.frac (471426590943398599833718469760397566154150100) (769053926635866155863905608561296266992884292019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (769053926635866155863905608561296266992884292019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5383377486451063091047339259929073868950190044133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 769053926635866155863905608561296266992884292019 + (471426590943398599833718469760397566154150100 : Int) * 7) * (5383377486451063091047339259929073868950190044133 : Int) = (772353912772469946062741637849619049955963342719 : Int) * 7 * 769053926635866155863905608561296266992884292019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH4)) = N3.frac (772353912772469946062741637849619049955963342719) (5383377486451063091047339259929073868950190044133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5383377486451063091047339259929073868950190044133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5383377486451063091047339259929073868950190044133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (772353912772469946062741637849619049955963342719 : Int) * 5383377486451063091047339259929073868950190044133 = (772353912772469946062741637849619049955963342719 : Int) * 5383377486451063091047339259929073868950190044133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH4)) = q11EdgeS001G013082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 3 2 q11EdgeS001G013082P00LogH4 q11EdgeS001G013082P00LogH3 q11EdgeS001G013082P00LogH4_exact hBridge32
theorem q11EdgeS001G013082P00LogH2_exact : hsum (q11EdgeS001G013082P00LogY ^ 2) 2 4 = q11EdgeS001G013082P00LogH2 := by
  have hBridge1 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt2 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge6 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge8 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogH2 = N3.frac (476346901078556776424496002769403448807694255464297336296634891920056928) (2372387559246253803248714769871600285524301637967077139380893878451565265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P00LogH3 = N3.frac (772353912772469946062741637849619049955963342719) (5383377486451063091047339259929073868950190044133) := rfl
  have hInt19 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5383377486451063091047339259929073868950190044133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (474477511849250760649742953974320057104860327593415427876178775690313053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (484075809908332723225 : Int) * (772353912772469946062741637849619049955963342719 : Int) * (474477511849250760649742953974320057104860327593415427876178775690313053 : Int) = (373877845861203154950609759016678340566785574176381684091223245948775 : Int) * 88137514607404066569241 * 5383377486451063091047339259929073868950190044133 := rfl
  have hBridge23 : ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH3) = N3.frac (373877845861203154950609759016678340566785574176381684091223245948775) (474477511849250760649742953974320057104860327593415427876178775690313053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (474477511849250760649742953974320057104860327593415427876178775690313053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2372387559246253803248714769871600285524301637967077139380893878451565265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 474477511849250760649742953974320057104860327593415427876178775690313053 + (373877845861203154950609759016678340566785574176381684091223245948775 : Int) * 5) * (2372387559246253803248714769871600285524301637967077139380893878451565265 : Int) = (476346901078556776424496002769403448807694255464297336296634891920056928 : Int) * 5 * 474477511849250760649742953974320057104860327593415427876178775690313053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH3)) = N3.frac (476346901078556776424496002769403448807694255464297336296634891920056928) (2372387559246253803248714769871600285524301637967077139380893878451565265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2372387559246253803248714769871600285524301637967077139380893878451565265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2372387559246253803248714769871600285524301637967077139380893878451565265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476346901078556776424496002769403448807694255464297336296634891920056928 : Int) * 2372387559246253803248714769871600285524301637967077139380893878451565265 = (476346901078556776424496002769403448807694255464297336296634891920056928 : Int) * 2372387559246253803248714769871600285524301637967077139380893878451565265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH3)) = q11EdgeS001G013082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 2 3 q11EdgeS001G013082P00LogH3 q11EdgeS001G013082P00LogH2 q11EdgeS001G013082P00LogH3_exact hBridge32
theorem q11EdgeS001G013082P00LogH1_exact : hsum (q11EdgeS001G013082P00LogY ^ 2) 1 5 = q11EdgeS001G013082P00LogH1 := by
  have hBridge1 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt2 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge6 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge8 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogH1 = N3.frac (13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151) (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P00LogH2 = N3.frac (476346901078556776424496002769403448807694255464297336296634891920056928) (2372387559246253803248714769871600285524301637967077139380893878451565265) := rfl
  have hInt19 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2372387559246253803248714769871600285524301637967077139380893878451565265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (484075809908332723225 : Int) * (476346901078556776424496002769403448807694255464297336296634891920056928 : Int) * (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) = (46117602387385364391319039268061029544526811700546441216682527104653025705790722081453550560 : Int) * 88137514607404066569241 * 2372387559246253803248714769871600285524301637967077139380893878451565265 := rfl
  have hBridge23 : ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH2) = N3.frac (46117602387385364391319039268061029544526811700546441216682527104653025705790722081453550560) (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 + (46117602387385364391319039268061029544526811700546441216682527104653025705790722081453550560 : Int) * 3) * (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) = (13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151 : Int) * 3 * 41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH2)) = N3.frac (13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151) (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151 : Int) * 41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 = (13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151 : Int) * 41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH2)) = q11EdgeS001G013082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 1 4 q11EdgeS001G013082P00LogH2 q11EdgeS001G013082P00LogH1 q11EdgeS001G013082P00LogH2_exact hBridge32
theorem q11EdgeS001G013082P00LogH0_exact : hsum (q11EdgeS001G013082P00LogY ^ 2) 0 6 = q11EdgeS001G013082P00LogH0 := by
  have hBridge1 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt2 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge6 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge8 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P00LogH0 = N3.frac (3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268) (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P00LogH1 = N3.frac (13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151) (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773) := rfl
  have hInt19 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (484075809908332723225 : Int) * (13985873812886743697447156738314399034689066053517050958221022716315303309049867274682450418151 : Int) * (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) = (6770223193248891927858013634054125369712455484719134347418113258059705213763957614785652133205952894594137799256975 : Int) * 88137514607404066569241 * 41819268631498074999167513097139014015433617725449513551013020567631950850032229657802990602773 := rfl
  have hBridge23 : ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH1) = N3.frac (6770223193248891927858013634054125369712455484719134347418113258059705213763957614785652133205952894594137799256975) (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 + (6770223193248891927858013634054125369712455484719134347418113258059705213763957614785652133205952894594137799256975 : Int) * 1) * (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) = (3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268 : Int) * 1 * 3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH1)) = N3.frac (3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268) (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268 : Int) * 3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 = (3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268 : Int) * 3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P00LogY ^ 2) * q11EdgeS001G013082P00LogH1)) = q11EdgeS001G013082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 0 5 q11EdgeS001G013082P00LogH1 q11EdgeS001G013082P00LogH0 q11EdgeS001G013082P00LogH1_exact hBridge32
theorem q11EdgeS001G013082P00LogP0_exact : (q11EdgeS001G013082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P00LogP0 := by
  have hBridge1 : q11EdgeS001G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P00LogP1_exact : (q11EdgeS001G013082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P00LogP1 := by
  have hBridge1 : q11EdgeS001G013082P00LogP1 = N3.frac (484075809908332723225) (88137514607404066569241) := rfl
  have hBridge2 : q11EdgeS001G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt4 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge8 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge10 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (484075809908332723225 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 1 * 88137514607404066569241 := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogP0 * (q11EdgeS001G013082P00LogY ^ 2)) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484075809908332723225 : Int) * 88137514607404066569241 = (484075809908332723225 : Int) * 88137514607404066569241 := rfl
  have hBridge19 : (q11EdgeS001G013082P00LogP0 * (q11EdgeS001G013082P00LogY ^ 2)) = q11EdgeS001G013082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 0 q11EdgeS001G013082P00LogP0 q11EdgeS001G013082P00LogP1 q11EdgeS001G013082P00LogP0_exact hBridge19
theorem q11EdgeS001G013082P00LogP2_exact : (q11EdgeS001G013082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P00LogP2 := by
  have hBridge1 : q11EdgeS001G013082P00LogP2 = N3.frac (234329389738408277497698264131344454400625) (7768221481170365210746521298598952191847316081) := rfl
  have hBridge2 : q11EdgeS001G013082P00LogP1 = N3.frac (484075809908332723225) (88137514607404066569241) := rfl
  have hBridge3 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt4 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge8 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge10 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge9.trans hBridge8
  have hInt11 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7768221481170365210746521298598952191847316081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484075809908332723225 : Int) * (484075809908332723225 : Int) * (7768221481170365210746521298598952191847316081 : Int) = (234329389738408277497698264131344454400625 : Int) * 88137514607404066569241 * 88137514607404066569241 := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogP1 * (q11EdgeS001G013082P00LogY ^ 2)) = N3.frac (234329389738408277497698264131344454400625) (7768221481170365210746521298598952191847316081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7768221481170365210746521298598952191847316081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7768221481170365210746521298598952191847316081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234329389738408277497698264131344454400625 : Int) * 7768221481170365210746521298598952191847316081 = (234329389738408277497698264131344454400625 : Int) * 7768221481170365210746521298598952191847316081 := rfl
  have hBridge19 : (q11EdgeS001G013082P00LogP1 * (q11EdgeS001G013082P00LogY ^ 2)) = q11EdgeS001G013082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 1 q11EdgeS001G013082P00LogP1 q11EdgeS001G013082P00LogP2 q11EdgeS001G013082P00LogP1_exact hBridge19
theorem q11EdgeS001G013082P00LogP3_exact : (q11EdgeS001G013082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P00LogP3 := by
  have hBridge1 : q11EdgeS001G013082P00LogP3 = N3.frac (113433189122945338014735543923642001949425604326846541392015625) (684671734270203117820696903281847124249437702155000617425943399264521) := rfl
  have hBridge2 : q11EdgeS001G013082P00LogP2 = N3.frac (234329389738408277497698264131344454400625) (7768221481170365210746521298598952191847316081) := rfl
  have hBridge3 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt4 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge8 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge10 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge9.trans hBridge8
  have hInt11 : (7768221481170365210746521298598952191847316081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (684671734270203117820696903281847124249437702155000617425943399264521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234329389738408277497698264131344454400625 : Int) * (484075809908332723225 : Int) * (684671734270203117820696903281847124249437702155000617425943399264521 : Int) = (113433189122945338014735543923642001949425604326846541392015625 : Int) * 7768221481170365210746521298598952191847316081 * 88137514607404066569241 := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogP2 * (q11EdgeS001G013082P00LogY ^ 2)) = N3.frac (113433189122945338014735543923642001949425604326846541392015625) (684671734270203117820696903281847124249437702155000617425943399264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (684671734270203117820696903281847124249437702155000617425943399264521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (684671734270203117820696903281847124249437702155000617425943399264521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113433189122945338014735543923642001949425604326846541392015625 : Int) * 684671734270203117820696903281847124249437702155000617425943399264521 = (113433189122945338014735543923642001949425604326846541392015625 : Int) * 684671734270203117820696903281847124249437702155000617425943399264521 := rfl
  have hBridge19 : (q11EdgeS001G013082P00LogP2 * (q11EdgeS001G013082P00LogY ^ 2)) = q11EdgeS001G013082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 2 q11EdgeS001G013082P00LogP2 q11EdgeS001G013082P00LogP3 q11EdgeS001G013082P00LogP2_exact hBridge19
theorem q11EdgeS001G013082P00LogP4_exact : (q11EdgeS001G013082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P00LogP4 := by
  have hBridge1 : q11EdgeS001G013082P00LogP4 = N3.frac (54910262895174842542402950557634888110411117590544657845937811731797859928000390625) (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561) := rfl
  have hBridge2 : q11EdgeS001G013082P00LogP3 = N3.frac (113433189122945338014735543923642001949425604326846541392015625) (684671734270203117820696903281847124249437702155000617425943399264521) := rfl
  have hBridge3 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt4 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge8 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge10 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge9.trans hBridge8
  have hInt11 : (684671734270203117820696903281847124249437702155000617425943399264521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113433189122945338014735543923642001949425604326846541392015625 : Int) * (484075809908332723225 : Int) * (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 : Int) = (54910262895174842542402950557634888110411117590544657845937811731797859928000390625 : Int) * 684671734270203117820696903281847124249437702155000617425943399264521 * 88137514607404066569241 := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogP3 * (q11EdgeS001G013082P00LogY ^ 2)) = N3.frac (54910262895174842542402950557634888110411117590544657845937811731797859928000390625) (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54910262895174842542402950557634888110411117590544657845937811731797859928000390625 : Int) * 60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 = (54910262895174842542402950557634888110411117590544657845937811731797859928000390625 : Int) * 60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 := rfl
  have hBridge19 : (q11EdgeS001G013082P00LogP3 * (q11EdgeS001G013082P00LogY ^ 2)) = q11EdgeS001G013082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 3 q11EdgeS001G013082P00LogP3 q11EdgeS001G013082P00LogP4 q11EdgeS001G013082P00LogP3_exact hBridge19
theorem q11EdgeS001G013082P00LogP5_exact : (q11EdgeS001G013082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P00LogP5 := by
  have hBridge1 : q11EdgeS001G013082P00LogP5 = N3.frac (26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625) (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201) := rfl
  have hBridge2 : q11EdgeS001G013082P00LogP4 = N3.frac (54910262895174842542402950557634888110411117590544657845937811731797859928000390625) (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561) := rfl
  have hBridge3 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt4 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge8 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge10 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge9.trans hBridge8
  have hInt11 : (60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54910262895174842542402950557634888110411117590544657845937811731797859928000390625 : Int) * (484075809908332723225 : Int) * (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 : Int) = (26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625 : Int) * 60345264980516702740501461900633497857768568146391794445906234585327490404086911483121198561 * 88137514607404066569241 := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogP4 * (q11EdgeS001G013082P00LogY ^ 2)) = N3.frac (26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625) (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625 : Int) * 5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 = (26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625 : Int) * 5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 := rfl
  have hBridge19 : (q11EdgeS001G013082P00LogP4 * (q11EdgeS001G013082P00LogY ^ 2)) = q11EdgeS001G013082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 4 q11EdgeS001G013082P00LogP4 q11EdgeS001G013082P00LogP5 q11EdgeS001G013082P00LogP4_exact hBridge19
theorem q11EdgeS001G013082P00LogP6_exact : (q11EdgeS001G013082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P00LogP6 := by
  have hBridge1 : q11EdgeS001G013082P00LogP6 = N3.frac (12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625) (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441) := rfl
  have hBridge2 : q11EdgeS001G013082P00LogP5 = N3.frac (26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625) (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201) := rfl
  have hBridge3 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hInt4 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge8 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge10 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge9.trans hBridge8
  have hInt11 : (5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26580729983261232728736162534225564203963273302834940912735673149936295103456774277740587870270009765625 : Int) * (484075809908332723225 : Int) * (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 : Int) = (12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625 : Int) * 5318681673707959962389040973555790748402714432151991765631679669151461284134928312665134419209661310308143216062201 * 88137514607404066569241 := rfl
  have hBridge15 : (q11EdgeS001G013082P00LogP5 * (q11EdgeS001G013082P00LogY ^ 2)) = N3.frac (12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625) (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625 : Int) * 468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 = (12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625 : Int) * 468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 := rfl
  have hBridge19 : (q11EdgeS001G013082P00LogP5 * (q11EdgeS001G013082P00LogY ^ 2)) = q11EdgeS001G013082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00LogY ^ 2) 5 q11EdgeS001G013082P00LogP5 q11EdgeS001G013082P00LogP6 q11EdgeS001G013082P00LogP5_exact hBridge19
def q11EdgeS001G013082P00LogPositive : QI := ⟨((1687515531789 : Rat) / 1099511627776), ((1687515531791 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P00LogPositive_exact : logPos q11EdgeS001G013082P00LogArgument q11EdgeS001G013082P00LogK = q11EdgeS001G013082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P00LogArgument q11EdgeS001G013082P00LogK q11EdgeS001G013082P00LogDown q11EdgeS001G013082P00LogUp q11EdgeS001G013082P00LogY q11EdgeS001G013082P00LogH0 q11EdgeS001G013082P00LogP6 q11EdgeS001G013082P00LogPositive
    q11EdgeS001G013082P00LogDown_exact q11EdgeS001G013082P00LogUp_exact q11EdgeS001G013082P00LogY_exact q11EdgeS001G013082P00LogH0_exact q11EdgeS001G013082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P00LogDown = N3.frac (159440676357) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G013082P00LogUp = N3.frac (1275525410857) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P00LogY = N3.frac (22001722885) (296879629829) := rfl
  have hBridge7 : q11EdgeS001G013082P00LogH0 = N3.frac (3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268) (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293) := rfl
  have hBridge8 : q11EdgeS001G013082P00LogP6 = N3.frac (12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625) (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (159440676357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159440676356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (296879629829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296879629828 rfl
  have hInt15 : (0 : Int) * 296879629829 ≤ (22001722885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22001722885 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G013082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22001722885 : Int) * (3692616623072865145863463408308217114012793556966049427930172123980022375119269278291723804645501240938137386530362268 : Int) * (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 : Int) = (81243927661393676102263025955934999610923934185080480866532426202160315573473681484668453338768193965044516206499162259196103180 : Int) * 296879629829 * 3685846399879616253935605394674162988643081101481330293582754010721962669905505320676938152512295288043543248731105293 := rfl
  have hBridge21 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0) = N3.frac (81243927661393676102263025955934999610923934185080480866532426202160315573473681484668453338768193965044516206499162259196103180) (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (81243927661393676102263025955934999610923934185080480866532426202160315573473681484668453338768193965044516206499162259196103180 : Int) * (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 : Int) = (162487855322787352204526051911869999221847868370160961733064852404320631146947362969336906677536387930089032412998324518392206360 : Int) * 1 * 1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) = N3.frac (162487855322787352204526051911869999221847868370160961733064852404320631146947362969336906677536387930089032412998324518392206360) (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (139169862388346995356874951654129248389179827449560117134489509193506011810160624613563900045198115717844610087656694692571556304087045212383366365589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22001722885 : Int) * (12867088394601884542504319617374146407764286530155965392848721375162151427553725371617790656210782706047583252082500244140625 : Int) * (139169862388346995356874951654129248389179827449560117134489509193506011810160624613563900045198115717844610087656694692571556304087045212383366365589 : Int) = (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125 : Int) * 296879629829 * 468775383708567630494015424596850534997100572154661857308757380199185521162975542419103384758546062966852885309067981795929148763729359441 := rfl
  have hBridge31 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) = N3.frac (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125) (139169862388346995356874951654129248389179827449560117134489509193506011810160624613563900045198115717844610087656694692571556304087045212383366365589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (296879629829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22001722885 : Int) * (22001722885 : Int) * (88137514607404066569241 : Int) = (484075809908332723225 : Int) * 296879629829 * 296879629829 := rfl
  have hBridge36 : (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) = N3.frac (484075809908332723225) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G013082P00LogY ^ 2) = (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogY) := pow_two q11EdgeS001G013082P00LogY
  have hBridge38 : (q11EdgeS001G013082P00LogY ^ 2) = N3.frac (484075809908332723225) (88137514607404066569241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88137514607404066569241 - (484075809908332723225 : Int) * 1) * (88137514607404066569241 : Int) = (87653438797495733846016 : Int) * 1 * 88137514607404066569241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2)) = N3.frac (87653438797495733846016) (88137514607404066569241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (139169862388346995356874951654129248389179827449560117134489509193506011810160624613563900045198115717844610087656694692571556304087045212383366365589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88137514607404066569241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138405502692585720577589390333708765212001525288412061906049126313763650417662457319210008743003476936092313418512038883857660592966983333952371032064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87653438797495733846016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125 : Int) * 88137514607404066569241 * (138405502692585720577589390333708765212001525288412061906049126313763650417662457319210008743003476936092313418512038883857660592966983333952371032064 : Int) = (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125 : Int) * 139169862388346995356874951654129248389179827449560117134489509193506011810160624613563900045198115717844610087656694692571556304087045212383366365589 * (87653438797495733846016 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))) = N3.frac (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125) (138405502692585720577589390333708765212001525288412061906049126313763650417662457319210008743003476936092313418512038883857660592966983333952371032064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (138405502692585720577589390333708765212001525288412061906049126313763650417662457319210008743003476936092313418512038883857660592966983333952371032064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125 : Int) * (69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 : Int) = (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125 : Int) * 1 * 138405502692585720577589390333708765212001525288412061906049126313763650417662457319210008743003476936092313418512038883857660592966983333952371032064 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2)))) = N3.frac (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125) (69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G013082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G013082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G013082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G013082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275525410857 : Int) * 137438953472 - (159440676357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G013082P00LogUp - q11EdgeS001G013082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275525410856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (159440676357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1275525410856 : Int) = (1 : Int) * 1099511627776 * (159440676357 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G013082P00LogUp - q11EdgeS001G013082P00LogDown) / q11EdgeS001G013082P00LogDown) = N3.frac (1) (1275525410856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((162487855322787352204526051911869999221847868370160961733064852404320631146947362969336906677536387930089032412998324518392206360 : Int) * 69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 - (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125 : Int) * 1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897) * (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) = (2373769880311981701895046005705746501456374224639600080453264081353059278888218952295264557491299326234506468172992758909687568762025477342853473555085 : Int) * 1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 * 69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) = N3.frac (2373769880311981701895046005705746501456374224639600080453264081353059278888218952295264557491299326234506468172992758909687568762025477342853473555085) (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G013082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2373769880311981701895046005705746501456374224639600080453264081353059278888218952295264557491299326234506468172992758909687568762025477342853473555085 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392) * (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 : Int) = (11699125087884570588648293620049065428368996514624463755170127713053526130758250155070446742782618193463548976356842322217067873022976936808527273068220363664092354289 : Int) * 15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) + ((q11EdgeS001G013082P00LogK : Rat) * L2.lo)) = N3.frac (11699125087884570588648293620049065428368996514624463755170127713053526130758250155070446742782618193463548976356842322217067873022976936808527273068220363664092354289) (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((162487855322787352204526051911869999221847868370160961733064852404320631146947362969336906677536387930089032412998324518392206360 : Int) * 69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 + (283098113194830193602945044136935200627048044636229746403107728422893777649444219075728274153891945247409340336286269529526876220703125 : Int) * 1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897) * (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) = (2373769880312112493223342017255191062066765488702289776649886019495897514658750329220538600720512312697165566251697062024922933018548118759667438398835 : Int) * 1094252714802812783630974193973880956138770248409802921113331904881501374481902938011759338414977371485508049316842613343862584897 * 69202751346292860288794695166854382606000762644206030953024563156881825208831228659605004371501738468046156709256019441928830296483491666976185516032 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) = N3.frac (2373769880312112493223342017255191062066765488702289776649886019495897514658750329220538600720512312697165566251697062024922933018548118759667438398835) (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275525410856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2373769880312112493223342017255191062066765488702289776649886019495897514658750329220538600720512312697165566251697062024922933018548118759667438398835 : Int) * 1275525410856 + (1 : Int) * 15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392) * (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) = (2373769880324645238886374806573873084188732899328458386395427084967862923834908812310615459554130503688938697683991195384284517461990953438202474474867 : Int) * 15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 * 1275525410856 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) + ((q11EdgeS001G013082P00LogUp - q11EdgeS001G013082P00LogDown) / q11EdgeS001G013082P00LogDown)) = N3.frac (2373769880324645238886374806573873084188732899328458386395427084967862923834908812310615459554130503688938697683991195384284517461990953438202474474867) (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G013082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2373769880324645238886374806573873084188732899328458386395427084967862923834908812310615459554130503688938697683991195384284517461990953438202474474867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392) * (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 : Int) = (11699125087890609033655284277850747845373477746245226117987002863713290816983658331584991375364954240204638673970859923061848925183069174794863084929619715332518390031 : Int) * 15985835560993650726711574583543362381986176170811593150148674089239701623240013820368756009816901586118662199838140491085559798487686575071498854203392 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) + ((q11EdgeS001G013082P00LogUp - q11EdgeS001G013082P00LogDown) / q11EdgeS001G013082P00LogDown)) + ((q11EdgeS001G013082P00LogK : Rat) * L2.hi)) = N3.frac (11699125087890609033655284277850747845373477746245226117987002863713290816983658331584991375364954240204638673970859923061848925183069174794863084929619715332518390031) (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687515531789 : Int) * 7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 ≤ (11699125087884570588648293620049065428368996514624463755170127713053526130758250155070446742782618193463548976356842322217067873022976936808527273068220363664092354289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6424100129544602351640023581682336784918058022405895418222411785746828220397919944371979887755985027668603021458376083491140864636923300417488603776868145894485131264 rfl
  have hInt114 : (11699125087884570588648293620049065428368996514624463755170127713053526130758250155070446742782618193463548976356842322217067873022976936808527273068220363664092354289 : Int) * 1099511627776 < ((1687515531789 : Int)+1) * 7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198540270862068565256593632302802290354586102012169247642854103058418906772649389834008047222929989515970247354824147624944091764752198102169892223131854105514868735 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) + ((q11EdgeS001G013082P00LogK : Rat) * L2.lo))) = N3.frac (1687515531789) 1099511627776 := root129_rdn_cert (1687515531789 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687515531791 : Int)-1) * 7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 < (11699125087890609033655284277850747845373477746245226117987002863713290816983658331584991375364954240204638673970859923061848925183069174794863084929619715332518390031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5440800228010089293496234479692378575431122156846124256040256397762010502754253720174145049713423458096145412604623227240033442894116747387519761919040128439661101055 rfl
  have hInt118 : (11699125087890609033655284277850747845373477746245226117987002863713290816983658331584991375364954240204638673970859923061848925183069174794863084929619715332518390031 : Int) * 1099511627776 ≤ (1687515531791 : Int) * 7622640400406670916896617213985139075272644124418064665865265888805247127170569334205987934978915017184573268813200231116084956401675498519658496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2181840172396581623400382734292760499841521967571940409825009491043236624416315614031842885265491559088427856208577003876051513507558751132138734080959871560338898944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) + ((q11EdgeS001G013082P00LogUp - q11EdgeS001G013082P00LogDown) / q11EdgeS001G013082P00LogDown)) + ((q11EdgeS001G013082P00LogK : Rat) * L2.hi))) = N3.frac (1687515531791) 1099511627776 := root129_rup_cert (1687515531791 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G013082P00LogPositive.lo = N3.frac (1687515531789) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G013082P00LogPositive.hi = N3.frac (1687515531791) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687515531789 : Int) * 1099511627776 = (1687515531789 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) + ((q11EdgeS001G013082P00LogK : Rat) * L2.lo))) = q11EdgeS001G013082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687515531791 : Int) * 1099511627776 = (1687515531791 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P00LogY * q11EdgeS001G013082P00LogP6) / ((1 : Rat) - (q11EdgeS001G013082P00LogY ^ 2))))) + ((q11EdgeS001G013082P00LogUp - q11EdgeS001G013082P00LogDown) / q11EdgeS001G013082P00LogDown)) + ((q11EdgeS001G013082P00LogK : Rat) * L2.hi))) = q11EdgeS001G013082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G013082P00LogValue : QI := ⟨((1687515531789 : Rat) / 1099511627776), ((1687515531791 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P00LogValue_exact : logI q11EdgeS001G013082P00LogArgument = q11EdgeS001G013082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P00LogArgument q11EdgeS001G013082P00LogK q11EdgeS001G013082P00LogPositive q11EdgeS001G013082P00LogValue q11EdgeS001G013082P00LogK_exact q11EdgeS001G013082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P00LogArgument = N3.frac (28417918913999729922610827869702596238881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (28417918913999729922610827869702596238881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28417918913999729922610827869702596238880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P00LogPositive.lo = N3.frac (1687515531789) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082P00LogPositive.hi = N3.frac (1687515531791) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082P00LogValue.lo = N3.frac (1687515531789) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082P00LogValue.hi = N3.frac (1687515531791) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1687515531789 : Int) * 1099511627776 = (1687515531789 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082P00LogPositive.lo = q11EdgeS001G013082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687515531791 : Int) * 1099511627776 = (1687515531791 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082P00LogPositive.hi = q11EdgeS001G013082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P00AtanMagnitude : Rat := ((168416046165106645359 : Rat) / 7345359631250000000)
def q11EdgeS001G013082P00AtanReduced : Rat := ((7345359631250000000 : Rat) / 168416046165106645359)
def q11EdgeS001G013082P00AtanRatio : Rat := ((7345359631250000000 : Rat) / 168416046165106645359)
def q11EdgeS001G013082P00AtanDown : Rat := ((5994313271 : Rat) / 137438953472)
def q11EdgeS001G013082P00AtanUp : Rat := ((47954506169 : Rat) / 1099511627776)
def q11EdgeS001G013082P00AtanIndex : Nat := 0
theorem q11EdgeS001G013082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P00AtanArgument = q11EdgeS001G013082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P00AtanArgument = N3.frac (168416046165106645359) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (168416046165106645359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168416046165106645359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P00AtanMagnitude = N3.frac (168416046165106645359) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168416046165106645359 : Int) * 7345359631250000000 = (168416046165106645359 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082P00AtanArgument = q11EdgeS001G013082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P00AtanMagnitude = q11EdgeS001G013082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P00AtanMagnitude = N3.frac (168416046165106645359) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (168416046165106645359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161070686533856645358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (168416046165106645359 : Int) = (7345359631250000000 : Int) * 1 * (168416046165106645359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P00AtanMagnitude) = N3.frac (7345359631250000000) (168416046165106645359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P00AtanReduced = N3.frac (7345359631250000000) (168416046165106645359) := rfl
  have hInt14 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 168416046165106645359 = (7345359631250000000 : Int) * 168416046165106645359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P00AtanMagnitude) = q11EdgeS001G013082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P00AtanIndex_exact : atIdx q11EdgeS001G013082P00AtanReduced = q11EdgeS001G013082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P00AtanReduced = N3.frac (7345359631250000000) (168416046165106645359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168416046165106645359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168416046165106645358 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 168416046165106645359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109653169115106645358 rfl
  have hBridge13 : q11EdgeS001G013082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P00AtanIndex]
theorem q11EdgeS001G013082P00AtanRatio_exact : (q11EdgeS001G013082P00AtanReduced - (q11EdgeS001G013082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P00AtanReduced * ((q11EdgeS001G013082P00AtanIndex : Rat) / 4)) = q11EdgeS001G013082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P00AtanReduced = N3.frac (7345359631250000000) (168416046165106645359) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 168416046165106645359) * (168416046165106645359 : Int) = (7345359631250000000 : Int) * 168416046165106645359 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P00AtanReduced - ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (168416046165106645359) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168416046165106645359 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P00AtanReduced * ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P00AtanReduced * ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (168416046165106645359 : Int) = (7345359631250000000 : Int) * 168416046165106645359 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P00AtanReduced - ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P00AtanReduced * ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (168416046165106645359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P00AtanRatio = N3.frac (7345359631250000000) (168416046165106645359) := rfl
  have hInt35 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168416046165106645359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 168416046165106645359 = (7345359631250000000 : Int) * 168416046165106645359 := rfl
  have hBridge38 : ((q11EdgeS001G013082P00AtanReduced - ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P00AtanReduced * ((q11EdgeS001G013082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P00AtanDown_exact : rdn q11EdgeS001G013082P00AtanRatio = q11EdgeS001G013082P00AtanDown := by
  have hBridge1 : q11EdgeS001G013082P00AtanRatio = N3.frac (7345359631250000000) (168416046165106645359) := rfl
  have hInt2 : 0 < (168416046165106645359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47954506168 : Int) * 168416046165106645359 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141027246354045925688 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((47954506168 : Int)+1) * 168416046165106645359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27388799811060719670 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P00AtanRatio) = N3.frac (47954506168) 1099511627776 := root129_rdn_cert (47954506168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47954506168 : Int) * 137438953472 = (5994313271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P00AtanRatio) = q11EdgeS001G013082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P00AtanUp_exact : rup q11EdgeS001G013082P00AtanRatio = q11EdgeS001G013082P00AtanUp := by
  have hBridge1 : q11EdgeS001G013082P00AtanRatio = N3.frac (7345359631250000000) (168416046165106645359) := rfl
  have hInt2 : 0 < (168416046165106645359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47954506169 : Int)-1) * 168416046165106645359 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141027246354045925687 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (47954506169 : Int) * 168416046165106645359 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27388799811060719671 rfl
  have hBridge5 : (rup q11EdgeS001G013082P00AtanRatio) = N3.frac (47954506169) 1099511627776 := root129_rup_cert (47954506169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P00AtanUp = N3.frac (47954506169) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47954506169 : Int) * 1099511627776 = (47954506169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P00AtanRatio) = q11EdgeS001G013082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P00AtanH0 : Rat := ((8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G013082P00AtanH1 : Rat := ((146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G013082P00AtanH2 : Rat := ((4664473793505270767605814726045753675342179330346924344351901815097077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G013082P00AtanH3 : Rat := ((35272199342182559374173050225889160461915692959 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G013082P00AtanH4 : Rat := ((207460739121946408927655 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G013082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P00AtanP1 : Rat := ((35931791590886719441 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G013082P00AtanP2 : Rat := ((1291093646930917564406412873747047352481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G013082P00AtanP3 : Rat := ((46391307845839610888606864027299423767432746838582482283121 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G013082P00AtanP4 : Rat := ((1666922805145376821576438357615193957077536042527857203703773522674871456855361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G013082P00AtanP5 : Rat := ((59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G013082P00AtanP6 : Rat := ((2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G013082P00AtanH6_exact : hsum (-q11EdgeS001G013082P00AtanDown ^ 2) 6 0 = q11EdgeS001G013082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge8 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (-35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P00AtanH5_exact : hsum (-q11EdgeS001G013082P00AtanDown ^ 2) 5 1 = q11EdgeS001G013082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge8 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (-35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-35931791590886719441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH6)) = q11EdgeS001G013082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P00AtanDown ^ 2) 5 0 q11EdgeS001G013082P00AtanH6 q11EdgeS001G013082P00AtanH5 q11EdgeS001G013082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7d08605fd801a7e : q11EdgeS001G013082P00AtanH4 = N3.frac (207460739121946408927655) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanH4_exact : hsum (-q11EdgeS001G013082P00AtanDown ^ 2) 4 2 = q11EdgeS001G013082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge8 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (-35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P00AtanH4 = N3.frac (207460739121946408927655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f7d08605fd801a7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35931791590886719441 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-35931791590886719441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH5) = N3.frac (-35931791590886719441) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-35931791590886719441 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207460739121946408927655 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH5)) = N3.frac (207460739121946408927655) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207460739121946408927655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207460739121946408927655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH5)) = q11EdgeS001G013082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P00AtanDown ^ 2) 4 1 q11EdgeS001G013082P00AtanH5 q11EdgeS001G013082P00AtanH4 q11EdgeS001G013082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60190892661b0f15 : q11EdgeS001G013082P00AtanH3 = N3.frac (35272199342182559374173050225889160461915692959) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanH3_exact : hsum (-q11EdgeS001G013082P00AtanDown ^ 2) 3 3 = q11EdgeS001G013082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge8 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (-35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P00AtanH3 = N3.frac (35272199342182559374173050225889160461915692959) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_60190892661b0f15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P00AtanH4 = N3.frac (207460739121946408927655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f7d08605fd801a7e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35931791590886719441 : Int) * (207460739121946408927655 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-7454436041421097431361073997977737651040855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH4) = N3.frac (-7454436041421097431361073997977737651040855) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-7454436041421097431361073997977737651040855 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35272199342182559374173050225889160461915692959 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH4)) = N3.frac (35272199342182559374173050225889160461915692959) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35272199342182559374173050225889160461915692959 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35272199342182559374173050225889160461915692959 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH4)) = q11EdgeS001G013082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P00AtanDown ^ 2) 3 2 q11EdgeS001G013082P00AtanH4 q11EdgeS001G013082P00AtanH3 q11EdgeS001G013082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_824008d3fd7de20f : q11EdgeS001G013082P00AtanH2 = N3.frac (4664473793505270767605814726045753675342179330346924344351901815097077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanH2_exact : hsum (-q11EdgeS001G013082P00AtanDown ^ 2) 2 4 = q11EdgeS001G013082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge8 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (-35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P00AtanH2 = N3.frac (4664473793505270767605814726045753675342179330346924344351901815097077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_824008d3fd7de20f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P00AtanH3 = N3.frac (35272199342182559374173050225889160461915692959) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_60190892661b0f15
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35931791590886719441 : Int) * (35272199342182559374173050225889160461915692959 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1267393315715515364049127556079467773091188171645967599859732115919 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH3) = N3.frac (-1267393315715515364049127556079467773091188171645967599859732115919) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1267393315715515364049127556079467773091188171645967599859732115919 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4664473793505270767605814726045753675342179330346924344351901815097077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH3)) = N3.frac (4664473793505270767605814726045753675342179330346924344351901815097077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4664473793505270767605814726045753675342179330346924344351901815097077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4664473793505270767605814726045753675342179330346924344351901815097077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH3)) = q11EdgeS001G013082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P00AtanDown ^ 2) 2 3 q11EdgeS001G013082P00AtanH3 q11EdgeS001G013082P00AtanH2 q11EdgeS001G013082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5db19142a64fc13b : q11EdgeS001G013082P00AtanH1 = N3.frac (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanH1_exact : hsum (-q11EdgeS001G013082P00AtanDown ^ 2) 1 5 = q11EdgeS001G013082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge8 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (-35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P00AtanH1 = N3.frac (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5db19142a64fc13b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P00AtanH2 = N3.frac (4664473793505270767605814726045753675342179330346924344351901815097077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_824008d3fd7de20f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-35931791590886719441 : Int) * (4664473793505270767605814726045753675342179330346924344351901815097077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-167602900229384164382867601134034034809100568473854560678276908730903896266952195478173957 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH2) = N3.frac (-167602900229384164382867601134034034809100568473854560678276908730903896266952195478173957) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-167602900229384164382867601134034034809100568473854560678276908730903896266952195478173957 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH2)) = N3.frac (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH2)) = q11EdgeS001G013082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P00AtanDown ^ 2) 1 4 q11EdgeS001G013082P00AtanH2 q11EdgeS001G013082P00AtanH1 q11EdgeS001G013082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec6481aea2d16c42 : q11EdgeS001G013082P00AtanH0 = N3.frac (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanH0_exact : hsum (-q11EdgeS001G013082P00AtanDown ^ 2) 0 6 = q11EdgeS001G013082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge8 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (-35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P00AtanH0 = N3.frac (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec6481aea2d16c42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P00AtanH1 = N3.frac (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5db19142a64fc13b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-35931791590886719441 : Int) * (146880931641416330188120555530917951966093774099285918532118111779038496180398916282135824123 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-5277695024414650366340809195884647335276297261916321114840685801888706687963789433762126034663231801822420875243 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH1) = N3.frac (-5277695024414650366340809195884647335276297261916321114840685801888706687963789433762126034663231801822420875243) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-5277695024414650366340809195884647335276297261916321114840685801888706687963789433762126034663231801822420875243 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH1)) = N3.frac (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P00AtanDown ^ 2)) * q11EdgeS001G013082P00AtanH1)) = q11EdgeS001G013082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P00AtanDown ^ 2) 0 5 q11EdgeS001G013082P00AtanH1 q11EdgeS001G013082P00AtanH0 q11EdgeS001G013082P00AtanH1_exact hBridge33
theorem q11EdgeS001G013082P00AtanP0_exact : (q11EdgeS001G013082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_112a7dd4fd0607ee : q11EdgeS001G013082P00AtanP1 = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanP1_exact : (q11EdgeS001G013082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P00AtanP1 = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_112a7dd4fd0607ee
  have hBridge2 : q11EdgeS001G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge10 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35931791590886719441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00AtanP0 * (q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35931791590886719441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (35931791590886719441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P00AtanP0 * (q11EdgeS001G013082P00AtanDown ^ 2)) = q11EdgeS001G013082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00AtanDown ^ 2) 0 q11EdgeS001G013082P00AtanP0 q11EdgeS001G013082P00AtanP1 q11EdgeS001G013082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4ee3bb6c290a3169 : q11EdgeS001G013082P00AtanP2 = N3.frac (1291093646930917564406412873747047352481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanP2_exact : (q11EdgeS001G013082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P00AtanP2 = N3.frac (1291093646930917564406412873747047352481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ee3bb6c290a3169
  have hBridge2 : q11EdgeS001G013082P00AtanP1 = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_112a7dd4fd0607ee
  have hBridge3 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge10 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35931791590886719441 : Int) * (35931791590886719441 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1291093646930917564406412873747047352481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00AtanP1 * (q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (1291093646930917564406412873747047352481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1291093646930917564406412873747047352481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1291093646930917564406412873747047352481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P00AtanP1 * (q11EdgeS001G013082P00AtanDown ^ 2)) = q11EdgeS001G013082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00AtanDown ^ 2) 1 q11EdgeS001G013082P00AtanP1 q11EdgeS001G013082P00AtanP2 q11EdgeS001G013082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_39a6a782dea36058 : q11EdgeS001G013082P00AtanP3 = N3.frac (46391307845839610888606864027299423767432746838582482283121) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanP3_exact : (q11EdgeS001G013082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P00AtanP3 = N3.frac (46391307845839610888606864027299423767432746838582482283121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_39a6a782dea36058
  have hBridge2 : q11EdgeS001G013082P00AtanP2 = N3.frac (1291093646930917564406412873747047352481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ee3bb6c290a3169
  have hBridge3 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge10 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1291093646930917564406412873747047352481 : Int) * (35931791590886719441 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (46391307845839610888606864027299423767432746838582482283121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00AtanP2 * (q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (46391307845839610888606864027299423767432746838582482283121) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46391307845839610888606864027299423767432746838582482283121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (46391307845839610888606864027299423767432746838582482283121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P00AtanP2 * (q11EdgeS001G013082P00AtanDown ^ 2)) = q11EdgeS001G013082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00AtanDown ^ 2) 2 q11EdgeS001G013082P00AtanP2 q11EdgeS001G013082P00AtanP3 q11EdgeS001G013082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_070fcfc772cffc40 : q11EdgeS001G013082P00AtanP4 = N3.frac (1666922805145376821576438357615193957077536042527857203703773522674871456855361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanP4_exact : (q11EdgeS001G013082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P00AtanP4 = N3.frac (1666922805145376821576438357615193957077536042527857203703773522674871456855361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_070fcfc772cffc40
  have hBridge2 : q11EdgeS001G013082P00AtanP3 = N3.frac (46391307845839610888606864027299423767432746838582482283121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_39a6a782dea36058
  have hBridge3 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge10 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46391307845839610888606864027299423767432746838582482283121 : Int) * (35931791590886719441 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1666922805145376821576438357615193957077536042527857203703773522674871456855361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00AtanP3 * (q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (1666922805145376821576438357615193957077536042527857203703773522674871456855361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1666922805145376821576438357615193957077536042527857203703773522674871456855361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1666922805145376821576438357615193957077536042527857203703773522674871456855361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P00AtanP3 * (q11EdgeS001G013082P00AtanDown ^ 2)) = q11EdgeS001G013082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00AtanDown ^ 2) 3 q11EdgeS001G013082P00AtanP3 q11EdgeS001G013082P00AtanP4 q11EdgeS001G013082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_652081970eb2490f : q11EdgeS001G013082P00AtanP5 = N3.frac (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanP5_exact : (q11EdgeS001G013082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P00AtanP5 = N3.frac (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_652081970eb2490f
  have hBridge2 : q11EdgeS001G013082P00AtanP4 = N3.frac (1666922805145376821576438357615193957077536042527857203703773522674871456855361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_070fcfc772cffc40
  have hBridge3 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge10 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1666922805145376821576438357615193957077536042527857203703773522674871456855361 : Int) * (35931791590886719441 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00AtanP4 * (q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P00AtanP4 * (q11EdgeS001G013082P00AtanDown ^ 2)) = q11EdgeS001G013082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00AtanDown ^ 2) 4 q11EdgeS001G013082P00AtanP4 q11EdgeS001G013082P00AtanP5 q11EdgeS001G013082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f866566aad4199f : q11EdgeS001G013082P00AtanP6 = N3.frac (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanP6_exact : (q11EdgeS001G013082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P00AtanP6 = N3.frac (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8f866566aad4199f
  have hBridge2 : q11EdgeS001G013082P00AtanP5 = N3.frac (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_652081970eb2490f
  have hBridge3 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5994313271 : Int) * (5994313271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (35931791590886719441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P00AtanDown ^ 2) = (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanDown) := pow_two q11EdgeS001G013082P00AtanDown
  have hBridge10 : (q11EdgeS001G013082P00AtanDown ^ 2) = N3.frac (35931791590886719441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59895522832579952462869858779273654842372933429550712566051820079909653705383371069183631323773201 : Int) * (35931791590886719441 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P00AtanP5 * (q11EdgeS001G013082P00AtanDown ^ 2)) = N3.frac (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P00AtanP5 * (q11EdgeS001G013082P00AtanDown ^ 2)) = q11EdgeS001G013082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P00AtanDown ^ 2) 5 q11EdgeS001G013082P00AtanP5 q11EdgeS001G013082P00AtanP6 q11EdgeS001G013082P00AtanP5_exact hBridge19
def q11EdgeS001G013082P00AtanSeries : QI := ⟨((12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Rat) / (45045 * 2 ^ 481)), ((12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G013082P00AtanShifted : QI := ⟨((12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Rat) / (45045 * 2 ^ 481)), ((12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G013082P00AtanPositive : QI := ⟨((8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G013082P00AtanValue : QI := ⟨((839592345959 : Rat) / 549755813888), ((104949043245 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_d37999dd47de7419 : q11EdgeS001G013082P00AtanSeries.lo = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfd8fae198dd603b : q11EdgeS001G013082P00AtanSeries.hi = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanSeries_exact : atser q11EdgeS001G013082P00AtanRatio = q11EdgeS001G013082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P00AtanRatio q11EdgeS001G013082P00AtanDown q11EdgeS001G013082P00AtanUp q11EdgeS001G013082P00AtanH0 q11EdgeS001G013082P00AtanP6 q11EdgeS001G013082P00AtanSeries
    q11EdgeS001G013082P00AtanDown_exact q11EdgeS001G013082P00AtanUp_exact q11EdgeS001G013082P00AtanH0_exact q11EdgeS001G013082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P00AtanDown = N3.frac (5994313271) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G013082P00AtanUp = N3.frac (47954506169) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P00AtanH0 = N3.frac (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec6481aea2d16c42
  have hBridge7 : q11EdgeS001G013082P00AtanP6 = N3.frac (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8f866566aad4199f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5994313271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5994313271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5994313271 : Int) * (8327727155470389455501998665108169419718025495472627911333940847749834067862685305326396112074237689547967983568917 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (49919005405303235760654094565282184603132129305427923906154052936395820841037209131414703201209406319665762474990269116197507 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanH0) = N3.frac (49919005405303235760654094565282184603132129305427923906154052936395820841037209131414703201209406319665762474990269116197507) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5994313271 : Int) * (2152153443647459838432455010985275311806245022655416021903549528979211968449196613773682833650376552652945852801500641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (12900681948484319154955180909459486587148837519981055920122473623565889385597052551231848400295337543714783582692447821061306711 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanP6) = N3.frac (12900681948484319154955180909459486587148837519981055920122473623565889385597052551231848400295337543714783582692447821061306711) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12900681948484319154955180909459486587148837519981055920122473623565889385597052551231848400295337543714783582692447821061306711 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (12900681948484319154955180909459486587148837519981055920122473623565889385597052551231848400295337543714783582692447821061306711 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanP6) / (13 : Rat)) = N3.frac (12900681948484319154955180909459486587148837519981055920122473623565889385597052551231848400295337543714783582692447821061306711) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((49919005405303235760654094565282184603132129305427923906154052936395820841037209131414703201209406319665762474990269116197507 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (12900681948484319154955180909459486587148837519981055920122473623565889385597052551231848400295337543714783582692447821061306711 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanH0) - ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanP6) / (13 : Rat))) = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((49919005405303235760654094565282184603132129305427923906154052936395820841037209131414703201209406319665762474990269116197507 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (12900681948484319154955180909459486587148837519981055920122473623565889385597052551231848400295337543714783582692447821061306711 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12258263575178017830423918822045030800083254430927838187695282777510236836502270639930644335772578277743033374191023211329850275100829909535215458959 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanH0) + ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanP6) / (13 : Rat))) = N3.frac (12258263575178017830423918822045030800083254430927838187695282777510236836502270639930644335772578277743033374191023211329850275100829909535215458959) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47954506169 : Int) * 137438953472 - (5994313271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G013082P00AtanUp - q11EdgeS001G013082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12258263575178017830423918822045030800083254430927838187695282777510236836502270639930644335772578277743033374191023211329850275100829909535215458959 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanH0) + ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P00AtanUp - q11EdgeS001G013082P00AtanDown)) = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P00AtanSeries.lo = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d37999dd47de7419
  have hBridge52 : q11EdgeS001G013082P00AtanSeries.hi = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cfd8fae198dd603b
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanH0) - ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanP6) / (13 : Rat))) = q11EdgeS001G013082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanH0) + ((q11EdgeS001G013082P00AtanDown * q11EdgeS001G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P00AtanUp - q11EdgeS001G013082P00AtanDown)) = q11EdgeS001G013082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c77dbf8e234b63fb : q11EdgeS001G013082P00AtanShifted.lo = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f27f7808b4a45c6 : q11EdgeS001G013082P00AtanShifted.hi = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanShifted_exact : atanS q11EdgeS001G013082P00AtanReduced = q11EdgeS001G013082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P00AtanReduced q11EdgeS001G013082P00AtanRatio q11EdgeS001G013082P00AtanIndex q11EdgeS001G013082P00AtanSeries q11EdgeS001G013082P00AtanShifted
    q11EdgeS001G013082P00AtanIndex_exact q11EdgeS001G013082P00AtanRatio_exact q11EdgeS001G013082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P00AtanSeries.lo = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d37999dd47de7419
  have hBridge5 : q11EdgeS001G013082P00AtanSeries.hi = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cfd8fae198dd603b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P00AtanSeries.lo) = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P00AtanSeries.hi) = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P00AtanShifted.lo = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c77dbf8e234b63fb
  have hBridge17 : q11EdgeS001G013082P00AtanShifted.hi = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f27f7808b4a45c6
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P00AtanSeries.lo) = q11EdgeS001G013082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P00AtanSeries.hi) = q11EdgeS001G013082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e988cd0b3df9e473 : q11EdgeS001G013082P00AtanPositive.lo = N3.frac (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_732d2e119efb5e0e : q11EdgeS001G013082P00AtanPositive.hi = N3.frac (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P00AtanPositive_exact : atanP q11EdgeS001G013082P00AtanMagnitude = q11EdgeS001G013082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P00AtanMagnitude q11EdgeS001G013082P00AtanReduced q11EdgeS001G013082P00AtanShifted q11EdgeS001G013082P00AtanPositive
    q11EdgeS001G013082P00AtanReduced_exact q11EdgeS001G013082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P00AtanMagnitude = N3.frac (168416046165106645359) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (168416046165106645359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161070686533856645358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P00AtanShifted.lo = N3.frac (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c77dbf8e234b63fb
  have hBridge24 : q11EdgeS001G013082P00AtanShifted.hi = N3.frac (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f27f7808b4a45c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12258263575433802598673103293801236197945091651630648930602784668333515946049863583157738159649361683050857435211996240906055431233767926178660358799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P00AtanShifted.hi) = N3.frac (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12258263575178017741022192919048699056243850728373596138753838764041519310053528428619030893585004097706323960144334033386400047042166509580359951729 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P00AtanShifted.lo) = N3.frac (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P00AtanPositive.lo = N3.frac (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e988cd0b3df9e473
  have hBridge46 : q11EdgeS001G013082P00AtanPositive.hi = N3.frac (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_732d2e119efb5e0e
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P00AtanShifted.hi) = q11EdgeS001G013082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P00AtanShifted.lo) = q11EdgeS001G013082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P00AtanValue_exact : atanI q11EdgeS001G013082P00AtanArgument = q11EdgeS001G013082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P00AtanArgument q11EdgeS001G013082P00AtanMagnitude q11EdgeS001G013082P00AtanPositive q11EdgeS001G013082P00AtanValue
    q11EdgeS001G013082P00AtanMagnitude_exact q11EdgeS001G013082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P00AtanArgument = N3.frac (168416046165106645359) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (168416046165106645359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168416046165106645359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P00AtanPositive.lo = N3.frac (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e988cd0b3df9e473
  have hBridge10 : q11EdgeS001G013082P00AtanPositive.hi = N3.frac (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_732d2e119efb5e0e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679184691918 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 260890844023036413240573642445433644335668818000372705157104498816710856147065443692611280466821891566696897531129686852034678074356246369630777393967892858404864 rfl
  have hInt13 : (8192250581166006006346890437233142512761190734726156221307972391461041447965705652597515118132019014475496089907614218062013175391862432137374716606869308795825389 : Int) * 1099511627776 < ((1679184691918 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5103304539010100719884122982922042866377740733099161348281109812642825504598797225615829439614316560615859411686848269092997596723981339522926022606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P00AtanPositive.lo) = N3.frac (1679184691918) 1099511627776 := root129_rdn_cert (1679184691918 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679184691920 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 260892748403095208982546841957191159245847794536572855298554167542009050690862350607880013533654364199190478328093150894044023217645877575601883411404597911093247 rfl
  have hInt17 : (8192250581170884715359057452485110435779209102406083752631851670362245230827431314962512142016138449002468390612429360997357860475542375792036943240222263815131923 : Int) * 1099511627776 ≤ (1679184691920 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5103302634630041924142149783410285351467561756562961198139660143917527310055000318700560706547484087983365830889884805050988251580691708316954916588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G013082P00AtanPositive.hi) = N3.frac (1679184691920) 1099511627776 := root129_rup_cert (1679184691920 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P00AtanValue.lo = N3.frac (839592345959) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G013082P00AtanValue.hi = N3.frac (104949043245) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679184691918 : Int) * 549755813888 = (839592345959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P00AtanPositive.lo) = q11EdgeS001G013082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679184691920 : Int) * 68719476736 = (104949043245 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P00AtanPositive.hi) = q11EdgeS001G013082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P00 : EV := ⟨⟨((-392795009487 : Rat) / 1099511627776), ((-392795009483 : Rat) / 1099511627776)⟩, ⟨((1687515531789 : Rat) / 2199023255552), ((1687515531791 : Rat) / 2199023255552)⟩, ⟨((839592345959 : Rat) / 549755813888), ((104949043245 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G013082P00AtU_exact : edge q11EdgeS001G013082P00U q11EdgeS001G013082Y = q11EdgeS001G013082P00 := by
  refine q11Edge082_exact q11EdgeS001G013082P00U q11EdgeS001G013082Y q11EdgeS001G013082P00LogArgument q11EdgeS001G013082P00AtanArgument q11EdgeS001G013082P00LogValue q11EdgeS001G013082P00AtanValue q11EdgeS001G013082P00
    q11EdgeS001G013082P00LogArgument_exact q11EdgeS001G013082P00AtanArgument_exact q11EdgeS001G013082P00LogValue_exact q11EdgeS001G013082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P00U = N3.frac (168416046165106645359) (78256693740363205000) := rfl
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
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (168416046165106645359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168416046165106645359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P00LogValue.lo = N3.frac (1687515531789) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082P00LogValue.hi = N3.frac (1687515531791) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1687515531789 : Int) * (2199023255552 : Int) = (1687515531789 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.lo) = N3.frac (1687515531789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1687515531791 : Int) * (2199023255552 : Int) = (1687515531791 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.hi) = N3.frac (1687515531791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P00AtanValue.lo = N3.frac (839592345959) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G013082P00AtanValue.hi = N3.frac (104949043245) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1687515531789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511507723763 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.lo) - (1 : Rat)) = N3.frac (-511507723763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168416046165106645359 : Int) * (-511507723763 : Int) * (172088289437669314886012764160000 : Int) = (-86146108419078025443726977965917 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.lo) - (1 : Rat))) = N3.frac (-86146108419078025443726977965917) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (839592345959 : Int) * (537775904492716609018789888 : Int) = (77088846558921533345234375 : Int) * 15651338748072641 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.lo) = N3.frac (77088846558921533345234375) (537775904492716609018789888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-86146108419078025443726977965917 : Int) * 537775904492716609018789888 + (77088846558921533345234375 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-61477677520223134773251977965917 : Int) * 172088289437669314886012764160000 * 537775904492716609018789888 := rfl
  have hBridge57 : ((q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.lo)) = N3.frac (-61477677520223134773251977965917) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1687515531791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511507723761 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.hi) - (1 : Rat)) = N3.frac (-511507723761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168416046165106645359 : Int) * (-511507723761 : Int) * (172088289437669314886012764160000 : Int) = (-86146108418741193351396764675199 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.hi) - (1 : Rat))) = N3.frac (-86146108418741193351396764675199) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67221988061589576127348736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (104949043245 : Int) * (67221988061589576127348736 : Int) = (9636105819876668792578125 : Int) * 15651338748072641 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.hi) = N3.frac (9636105819876668792578125) (67221988061589576127348736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67221988061589576127348736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-86146108418741193351396764675199 : Int) * 67221988061589576127348736 + (9636105819876668792578125 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-61477677519856921242396764675199 : Int) * 172088289437669314886012764160000 * 67221988061589576127348736 := rfl
  have hBridge77 : ((q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.hi)) = N3.frac (-61477677519856921242396764675199) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-392795009487 : Int) * 172088289437669314886012764160000 ≤ (-61477677520223134773251977965917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122378362548463063513207467409408 rfl
  have hInt80 : (-61477677520223134773251977965917 : Int) * 1099511627776 < ((-392795009487 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49709926889206251372805296750591 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.lo))) = N3.frac (-392795009487) 1099511627776 := root129_rdn_cert (-392795009487 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-392795009483 : Int)-1) * 172088289437669314886012764160000 < (-61477677519856921242396764675199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8769529659667085508186866712575 rfl
  have hInt84 : (-61477677519856921242396764675199 : Int) * 1099511627776 ≤ (-392795009483 : Int) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163318759778002229377825897447424 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.hi))) = N3.frac (-392795009483) 1099511627776 := root129_rup_cert (-392795009483 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P00.g.lo = N3.frac (-392795009487) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-392795009487 : Int) * 1099511627776 = (-392795009487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.lo))) = q11EdgeS001G013082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P00.g.hi = N3.frac (-392795009483) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-392795009483 : Int) * 1099511627776 = (-392795009483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P00AtanValue.hi))) = q11EdgeS001G013082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P00.l.lo = N3.frac (1687515531789) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1687515531789 : Int) * 2199023255552 = (1687515531789 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.lo) = q11EdgeS001G013082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P00.l.hi = N3.frac (1687515531791) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1687515531791 : Int) * 2199023255552 = (1687515531791 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P00LogValue.hi) = q11EdgeS001G013082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P00.a.lo = N3.frac (839592345959) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839592345959 : Int) * 549755813888 = (839592345959 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G013082P00AtanValue.lo = q11EdgeS001G013082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P00.a.hi = N3.frac (104949043245) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (104949043245 : Int) * 68719476736 = (104949043245 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G013082P00AtanValue.hi = q11EdgeS001G013082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P00_exact : edge (q11EdgeS001G013082X - pinnedEdge 0) q11EdgeS001G013082Y = q11EdgeS001G013082P00 := by
  rw [q11EdgeS001G013082P00U_exact]
  exact q11EdgeS001G013082P00AtU_exact

end Li2Lean.P0.Q11Data
end
