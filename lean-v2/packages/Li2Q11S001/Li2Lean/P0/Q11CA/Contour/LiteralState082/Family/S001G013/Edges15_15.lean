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
def q11EdgeS001G013082E2U : Rat := ((31466832119471036609 : Rat) / 78256693740363205000)
def q11EdgeS001G013082E2LogArgument : Rat := ((1044115831747371225932396464429018218881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082E2AtanArgument : Rat := ((31466832119471036609 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082E2U_exact : q11EdgeS001G013082X - 2 = q11EdgeS001G013082E2U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 1 - (2 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (31466832119471036609 : Int) * 78256693740363205000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082X - (2 : Rat)) = N3.frac (31466832119471036609) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082E2U = N3.frac (31466832119471036609) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31466832119471036609 : Int) * 78256693740363205000 = (31466832119471036609 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X - (2 : Rat)) = q11EdgeS001G013082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082E2LogArgument_exact : q11EdgeS001G013082E2U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082E2LogArgument := by
  have hBridge1 : q11EdgeS001G013082E2U = N3.frac (31466832119471036609) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31466832119471036609 : Int) * (31466832119471036609 : Int) * (6124110115173001632499805317872025000000 : Int) = (990161523634974089955833964429018218881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082E2U * q11EdgeS001G013082E2U) = N3.frac (990161523634974089955833964429018218881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2U ^ 2) = (q11EdgeS001G013082E2U * q11EdgeS001G013082E2U) := pow_two q11EdgeS001G013082E2U
  have hBridge8 : (q11EdgeS001G013082E2U ^ 2) = N3.frac (990161523634974089955833964429018218881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((990161523634974089955833964429018218881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (1044115831747371225932396464429018218881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082E2U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (1044115831747371225932396464429018218881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082E2LogArgument = N3.frac (1044115831747371225932396464429018218881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1044115831747371225932396464429018218881 : Int) * 6124110115173001632499805317872025000000 = (1044115831747371225932396464429018218881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082E2U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082E2AtanArgument_exact : q11EdgeS001G013082E2U / q11EdgeS001G013082Y = q11EdgeS001G013082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G013082E2U = N3.frac (31466832119471036609) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31466832119471036609 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (31466832119471036609 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082E2U / q11EdgeS001G013082Y) = N3.frac (31466832119471036609) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082E2AtanArgument = N3.frac (31466832119471036609) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31466832119471036609 : Int) * 7345359631250000000 = (31466832119471036609 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082E2U / q11EdgeS001G013082Y) = q11EdgeS001G013082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082E2LogK : Int := -2
def q11EdgeS001G013082E2LogDown : Rat := ((749834654283 : Rat) / 1099511627776)
def q11EdgeS001G013082E2LogUp : Rat := ((187458663571 : Rat) / 274877906944)
def q11EdgeS001G013082E2LogY : Rat := ((-349676973493 : Rat) / 1849346282059)
theorem q11EdgeS001G013082E2LogK_exact : logRed q11EdgeS001G013082E2LogArgument = q11EdgeS001G013082E2LogK := by
  have hBridge1 : q11EdgeS001G013082E2LogArgument = N3.frac (1044115831747371225932396464429018218881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1558061421742922406306660803052127276479 : Int) * 1044115831747371225932396464429018218881 + (265638038291649391284153642175387663441 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082E2LogArgument.num = (1044115831747371225932396464429018218881 : Int) ∧ q11EdgeS001G013082E2LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-1558061421742922406306660803052127276479) (265638038291649391284153642175387663441) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1044115831747371225932396464429018218881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1044115831747371225932396464429018218881 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1044115831747371225932396464429018218881 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (765513764396625204062475664734003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1044115831747371225932396464429018218881 : Int) * 8 * (765513764396625204062475664734003125000 : Int) = (1044115831747371225932396464429018218881 : Int) * 6124110115173001632499805317872025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G013082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1044115831747371225932396464429018218881) (765513764396625204062475664734003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (765513764396625204062475664734003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765513764396625204062475664734003124999 rfl
  have hInt42 : (4 : Int) * 765513764396625204062475664734003125000 < (1044115831747371225932396464429018218881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70292437655612861547286734351042156642 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G013082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1044115831747371225932396464429018218881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G013082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G013082E2LogDown_exact : rdn (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK) = q11EdgeS001G013082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G013082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G013082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G013082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G013082E2LogArgument = N3.frac (1044115831747371225932396464429018218881) (6124110115173001632499805317872025000000) := rfl
  have hInt11 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1044115831747371225932396464429018218881 : Int) * 4 * (1531027528793250408124951329468006250000 : Int) = (1044115831747371225932396464429018218881 : Int) * 6124110115173001632499805317872025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK) = N3.frac (1044115831747371225932396464429018218881) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1531027528793250408124951329468006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (749834654283 : Int) * 1531027528793250408124951329468006250000 ≤ (1044115831747371225932396464429018218881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801527073652365539093407473375298488656 rfl
  have hInt19 : (1044115831747371225932396464429018218881 : Int) * 1099511627776 < ((749834654283 : Int)+1) * 1531027528793250408124951329468006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729500455140884869031543856092707761343 rfl
  have hBridge20 : (rdn (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK)) = N3.frac (749834654283) 1099511627776 := root129_rdn_cert (749834654283 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G013082E2LogDown = N3.frac (749834654283) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (749834654283 : Int) * 1099511627776 = (749834654283 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK)) = q11EdgeS001G013082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G013082E2LogUp_exact : rup (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK) = q11EdgeS001G013082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G013082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G013082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G013082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G013082E2LogArgument = N3.frac (1044115831747371225932396464429018218881) (6124110115173001632499805317872025000000) := rfl
  have hInt18 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1044115831747371225932396464429018218881 : Int) * 4 * (1531027528793250408124951329468006250000 : Int) = (1044115831747371225932396464429018218881 : Int) * 6124110115173001632499805317872025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK) = N3.frac (1044115831747371225932396464429018218881) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1531027528793250408124951329468006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((749834654284 : Int)-1) * 1531027528793250408124951329468006250000 < (1044115831747371225932396464429018218881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801527073652365539093407473375298488655 rfl
  have hInt26 : (1044115831747371225932396464429018218881 : Int) * 1099511627776 ≤ (749834654284 : Int) * 1531027528793250408124951329468006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729500455140884869031543856092707761344 rfl
  have hBridge27 : (rup (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK)) = N3.frac (749834654284) 1099511627776 := root129_rup_cert (749834654284 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G013082E2LogUp = N3.frac (187458663571) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (749834654284 : Int) * 274877906944 = (187458663571 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G013082E2LogArgument / pow2z q11EdgeS001G013082E2LogK)) = q11EdgeS001G013082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G013082E2LogY_exact : logCoordinate q11EdgeS001G013082E2LogDown = q11EdgeS001G013082E2LogY := by
  have hBridge1 : q11EdgeS001G013082E2LogDown = N3.frac (749834654283) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((749834654283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349676973493 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082E2LogDown - (1 : Rat)) = N3.frac (-349676973493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((749834654283 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849346282059 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082E2LogDown + (1 : Rat)) = N3.frac (1849346282059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349676973493 : Int) * 1099511627776 * (1849346282059 : Int) = (-349676973493 : Int) * 1099511627776 * (1849346282059 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082E2LogDown - (1 : Rat)) / (q11EdgeS001G013082E2LogDown + (1 : Rat))) = N3.frac (-349676973493) (1849346282059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082E2LogDown = ((q11EdgeS001G013082E2LogDown - (1 : Rat)) / (q11EdgeS001G013082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082E2LogDown = N3.frac (-349676973493) (1849346282059) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt23 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349676973493 : Int) * 1849346282059 = (-349676973493 : Int) * 1849346282059 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082E2LogDown = q11EdgeS001G013082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082E2LogH0 : Rat := ((1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548 : Rat) / 1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465)
def q11EdgeS001G013082E2LogH1 : Rat := ((161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267 : Rat) / 474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265)
def q11EdgeS001G013082E2LogH2 : Rat := ((28451383728471310767213156223577642867935485101986934613983195454300048481888 : Rat) / 138615779046164770850045237932622684487098242743880387796973854057419800286065)
def q11EdgeS001G013082E2LogH3 : Rat := ((1191141213768501420499740935597232243917376566970815 : Rat) / 8105992334799143311473621661100098954660022383147173)
def q11EdgeS001G013082E2LogH4 : Rat := ((38721364252740928259663732 : Rat) / 338588085425579192142668619)
def q11EdgeS001G013082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082E2LogP1 : Rat := ((122273985791224224621049 : Rat) / 3420081670965446385279481)
def q11EdgeS001G013082E2LogP2 : Rat := ((14950927601272503571937325847710202567653860401 : Rat) / 11696958636073799872256308313275756067330479629361)
def q11EdgeS001G013082E2LogP3 : Rat := ((1828109509083616181349787688729055484442021095733274775824416172180649 : Rat) / 40004553837276990144313199980554887297863850719734599652806307087278441641)
def q11EdgeS001G013082E2LogP4 : Rat := ((223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801 : Rat) / 136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321)
def q11EdgeS001G013082E2LogP5 : Rat := ((27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249 : Rat) / 467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401)
def q11EdgeS001G013082E2LogP6 : Rat := ((3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201 : Rat) / 1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881)
theorem q11EdgeS001G013082E2LogH6_exact : hsum (q11EdgeS001G013082E2LogY ^ 2) 6 0 = q11EdgeS001G013082E2LogH6 := by
  have hBridge1 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt2 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge6 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge8 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082E2LogH5_exact : hsum (q11EdgeS001G013082E2LogY ^ 2) 5 1 = q11EdgeS001G013082E2LogH5 := by
  have hBridge1 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt2 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge6 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge8 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122273985791224224621049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3420081670965446385279481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH6)) = q11EdgeS001G013082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 5 0 q11EdgeS001G013082E2LogH6 q11EdgeS001G013082E2LogH5 q11EdgeS001G013082E2LogH6_exact hBridge32
theorem q11EdgeS001G013082E2LogH4_exact : hsum (q11EdgeS001G013082E2LogY ^ 2) 4 2 = q11EdgeS001G013082E2LogH4 := by
  have hBridge1 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt2 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge6 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge8 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E2LogH4 = N3.frac (38721364252740928259663732) (338588085425579192142668619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37620898380619910238074291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122273985791224224621049 : Int) * (1 : Int) * (37620898380619910238074291 : Int) = (122273985791224224621049 : Int) * 3420081670965446385279481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH5) = N3.frac (122273985791224224621049) (37620898380619910238074291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37620898380619910238074291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338588085425579192142668619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37620898380619910238074291 + (122273985791224224621049 : Int) * 9) * (338588085425579192142668619 : Int) = (38721364252740928259663732 : Int) * 9 * 37620898380619910238074291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH5)) = N3.frac (38721364252740928259663732) (338588085425579192142668619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338588085425579192142668619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338588085425579192142668619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38721364252740928259663732 : Int) * 338588085425579192142668619 = (38721364252740928259663732 : Int) * 338588085425579192142668619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH5)) = q11EdgeS001G013082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 4 1 q11EdgeS001G013082E2LogH5 q11EdgeS001G013082E2LogH4 q11EdgeS001G013082E2LogH5_exact hBridge32
theorem q11EdgeS001G013082E2LogH3_exact : hsum (q11EdgeS001G013082E2LogY ^ 2) 3 3 = q11EdgeS001G013082E2LogH3 := by
  have hBridge1 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt2 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge6 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge8 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E2LogH3 = N3.frac (1191141213768501420499740935597232243917376566970815) (8105992334799143311473621661100098954660022383147173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E2LogH4 = N3.frac (38721364252740928259663732) (338588085425579192142668619) := rfl
  have hInt19 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338588085425579192142668619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1157998904971306187353374523014299850665717483306739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122273985791224224621049 : Int) * (38721364252740928259663732 : Int) * (1157998904971306187353374523014299850665717483306739 : Int) = (4734615542456461878052344654704627607379869094868 : Int) * 3420081670965446385279481 * 338588085425579192142668619 := rfl
  have hBridge23 : ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH4) = N3.frac (4734615542456461878052344654704627607379869094868) (1157998904971306187353374523014299850665717483306739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1157998904971306187353374523014299850665717483306739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8105992334799143311473621661100098954660022383147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1157998904971306187353374523014299850665717483306739 + (4734615542456461878052344654704627607379869094868 : Int) * 7) * (8105992334799143311473621661100098954660022383147173 : Int) = (1191141213768501420499740935597232243917376566970815 : Int) * 7 * 1157998904971306187353374523014299850665717483306739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH4)) = N3.frac (1191141213768501420499740935597232243917376566970815) (8105992334799143311473621661100098954660022383147173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8105992334799143311473621661100098954660022383147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8105992334799143311473621661100098954660022383147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1191141213768501420499740935597232243917376566970815 : Int) * 8105992334799143311473621661100098954660022383147173 = (1191141213768501420499740935597232243917376566970815 : Int) * 8105992334799143311473621661100098954660022383147173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH4)) = q11EdgeS001G013082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 3 2 q11EdgeS001G013082E2LogH4 q11EdgeS001G013082E2LogH3 q11EdgeS001G013082E2LogH4_exact hBridge32
theorem q11EdgeS001G013082E2LogH2_exact : hsum (q11EdgeS001G013082E2LogY ^ 2) 2 4 = q11EdgeS001G013082E2LogH2 := by
  have hBridge1 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt2 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge6 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge8 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E2LogH2 = N3.frac (28451383728471310767213156223577642867935485101986934613983195454300048481888) (138615779046164770850045237932622684487098242743880387796973854057419800286065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E2LogH3 = N3.frac (1191141213768501420499740935597232243917376566970815) (8105992334799143311473621661100098954660022383147173) := rfl
  have hInt19 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8105992334799143311473621661100098954660022383147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27723155809232954170009047586524536897419648548776077559394770811483960057213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122273985791224224621049 : Int) * (1191141213768501420499740935597232243917376566970815 : Int) * (27723155809232954170009047586524536897419648548776077559394770811483960057213 : Int) = (145645583847671319440821727410621194103167310642171410917684928563217684935 : Int) * 3420081670965446385279481 * 8105992334799143311473621661100098954660022383147173 := rfl
  have hBridge23 : ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH3) = N3.frac (145645583847671319440821727410621194103167310642171410917684928563217684935) (27723155809232954170009047586524536897419648548776077559394770811483960057213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27723155809232954170009047586524536897419648548776077559394770811483960057213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138615779046164770850045237932622684487098242743880387796973854057419800286065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27723155809232954170009047586524536897419648548776077559394770811483960057213 + (145645583847671319440821727410621194103167310642171410917684928563217684935 : Int) * 5) * (138615779046164770850045237932622684487098242743880387796973854057419800286065 : Int) = (28451383728471310767213156223577642867935485101986934613983195454300048481888 : Int) * 5 * 27723155809232954170009047586524536897419648548776077559394770811483960057213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH3)) = N3.frac (28451383728471310767213156223577642867935485101986934613983195454300048481888) (138615779046164770850045237932622684487098242743880387796973854057419800286065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138615779046164770850045237932622684487098242743880387796973854057419800286065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138615779046164770850045237932622684487098242743880387796973854057419800286065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28451383728471310767213156223577642867935485101986934613983195454300048481888 : Int) * 138615779046164770850045237932622684487098242743880387796973854057419800286065 = (28451383728471310767213156223577642867935485101986934613983195454300048481888 : Int) * 138615779046164770850045237932622684487098242743880387796973854057419800286065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH3)) = q11EdgeS001G013082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 2 3 q11EdgeS001G013082E2LogH3 q11EdgeS001G013082E2LogH2 q11EdgeS001G013082E2LogH3_exact hBridge32
theorem q11EdgeS001G013082E2LogH1_exact : hsum (q11EdgeS001G013082E2LogY ^ 2) 1 5 = q11EdgeS001G013082E2LogH1 := by
  have hBridge1 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt2 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge6 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge8 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E2LogH1 = N3.frac (161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267) (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E2LogH2 = N3.frac (28451383728471310767213156223577642867935485101986934613983195454300048481888) (138615779046164770850045237932622684487098242743880387796973854057419800286065) := rfl
  have hInt19 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138615779046164770850045237932622684487098242743880387796973854057419800286065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122273985791224224621049 : Int) * (28451383728471310767213156223577642867935485101986934613983195454300048481888 : Int) * (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) = (3478864089755769155636202937118842606627254927756134120557800316422629441022178960621801664540060512 : Int) * 3420081670965446385279481 * 138615779046164770850045237932622684487098242743880387796973854057419800286065 := rfl
  have hBridge23 : ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH2) = N3.frac (3478864089755769155636202937118842606627254927756134120557800316422629441022178960621801664540060512) (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 + (3478864089755769155636202937118842606627254927756134120557800316422629441022178960621801664540060512 : Int) * 3) * (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) = (161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267 : Int) * 3 * 474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH2)) = N3.frac (161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267) (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267 : Int) * 474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 = (161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267 : Int) * 474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH2)) = q11EdgeS001G013082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 1 4 q11EdgeS001G013082E2LogH2 q11EdgeS001G013082E2LogH1 q11EdgeS001G013082E2LogH2_exact hBridge32
theorem q11EdgeS001G013082E2LogH0_exact : hsum (q11EdgeS001G013082E2LogY ^ 2) 0 6 = q11EdgeS001G013082E2LogH0 := by
  have hBridge1 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt2 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge6 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge8 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E2LogH0 = N3.frac (1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548) (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E2LogH1 = N3.frac (161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267) (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265) := rfl
  have hInt19 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122273985791224224621049 : Int) * (161504625830550542291239216136879598143618917910178706472888621977197810259212592709946856107464971267 : Int) * (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) = (19747814324021721895350844229935088455921549179475078925282620349844207832286495579988596616110810079515006531599384748399083 : Int) * 3420081670965446385279481 * 474077285222384319406809039599282266610974988947267717056992464982325542454571241247975163328774732265 := rfl
  have hBridge23 : ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH1) = N3.frac (19747814324021721895350844229935088455921549179475078925282620349844207832286495579988596616110810079515006531599384748399083) (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 + (19747814324021721895350844229935088455921549179475078925282620349844207832286495579988596616110810079515006531599384748399083 : Int) * 1) * (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) = (1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548 : Int) * 1 * 1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH1)) = N3.frac (1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548) (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548 : Int) * 1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 = (1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548 : Int) * 1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082E2LogY ^ 2) * q11EdgeS001G013082E2LogH1)) = q11EdgeS001G013082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 0 5 q11EdgeS001G013082E2LogH1 q11EdgeS001G013082E2LogH0 q11EdgeS001G013082E2LogH1_exact hBridge32
theorem q11EdgeS001G013082E2LogP0_exact : (q11EdgeS001G013082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082E2LogP0 := by
  have hBridge1 : q11EdgeS001G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082E2LogP1_exact : (q11EdgeS001G013082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082E2LogP1 := by
  have hBridge1 : q11EdgeS001G013082E2LogP1 = N3.frac (122273985791224224621049) (3420081670965446385279481) := rfl
  have hBridge2 : q11EdgeS001G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt4 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge8 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge10 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122273985791224224621049 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1 * 3420081670965446385279481 := rfl
  have hBridge15 : (q11EdgeS001G013082E2LogP0 * (q11EdgeS001G013082E2LogY ^ 2)) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122273985791224224621049 : Int) * 3420081670965446385279481 = (122273985791224224621049 : Int) * 3420081670965446385279481 := rfl
  have hBridge19 : (q11EdgeS001G013082E2LogP0 * (q11EdgeS001G013082E2LogY ^ 2)) = q11EdgeS001G013082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 0 q11EdgeS001G013082E2LogP0 q11EdgeS001G013082E2LogP1 q11EdgeS001G013082E2LogP0_exact hBridge19
theorem q11EdgeS001G013082E2LogP2_exact : (q11EdgeS001G013082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082E2LogP2 := by
  have hBridge1 : q11EdgeS001G013082E2LogP2 = N3.frac (14950927601272503571937325847710202567653860401) (11696958636073799872256308313275756067330479629361) := rfl
  have hBridge2 : q11EdgeS001G013082E2LogP1 = N3.frac (122273985791224224621049) (3420081670965446385279481) := rfl
  have hBridge3 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt4 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge8 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge10 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge9.trans hBridge8
  have hInt11 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11696958636073799872256308313275756067330479629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122273985791224224621049 : Int) * (122273985791224224621049 : Int) * (11696958636073799872256308313275756067330479629361 : Int) = (14950927601272503571937325847710202567653860401 : Int) * 3420081670965446385279481 * 3420081670965446385279481 := rfl
  have hBridge15 : (q11EdgeS001G013082E2LogP1 * (q11EdgeS001G013082E2LogY ^ 2)) = N3.frac (14950927601272503571937325847710202567653860401) (11696958636073799872256308313275756067330479629361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11696958636073799872256308313275756067330479629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11696958636073799872256308313275756067330479629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14950927601272503571937325847710202567653860401 : Int) * 11696958636073799872256308313275756067330479629361 = (14950927601272503571937325847710202567653860401 : Int) * 11696958636073799872256308313275756067330479629361 := rfl
  have hBridge19 : (q11EdgeS001G013082E2LogP1 * (q11EdgeS001G013082E2LogY ^ 2)) = q11EdgeS001G013082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 1 q11EdgeS001G013082E2LogP1 q11EdgeS001G013082E2LogP2 q11EdgeS001G013082E2LogP1_exact hBridge19
theorem q11EdgeS001G013082E2LogP3_exact : (q11EdgeS001G013082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082E2LogP3 := by
  have hBridge1 : q11EdgeS001G013082E2LogP3 = N3.frac (1828109509083616181349787688729055484442021095733274775824416172180649) (40004553837276990144313199980554887297863850719734599652806307087278441641) := rfl
  have hBridge2 : q11EdgeS001G013082E2LogP2 = N3.frac (14950927601272503571937325847710202567653860401) (11696958636073799872256308313275756067330479629361) := rfl
  have hBridge3 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt4 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge8 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge10 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge9.trans hBridge8
  have hInt11 : (11696958636073799872256308313275756067330479629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40004553837276990144313199980554887297863850719734599652806307087278441641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14950927601272503571937325847710202567653860401 : Int) * (122273985791224224621049 : Int) * (40004553837276990144313199980554887297863850719734599652806307087278441641 : Int) = (1828109509083616181349787688729055484442021095733274775824416172180649 : Int) * 11696958636073799872256308313275756067330479629361 * 3420081670965446385279481 := rfl
  have hBridge15 : (q11EdgeS001G013082E2LogP2 * (q11EdgeS001G013082E2LogY ^ 2)) = N3.frac (1828109509083616181349787688729055484442021095733274775824416172180649) (40004553837276990144313199980554887297863850719734599652806307087278441641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40004553837276990144313199980554887297863850719734599652806307087278441641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40004553837276990144313199980554887297863850719734599652806307087278441641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1828109509083616181349787688729055484442021095733274775824416172180649 : Int) * 40004553837276990144313199980554887297863850719734599652806307087278441641 = (1828109509083616181349787688729055484442021095733274775824416172180649 : Int) * 40004553837276990144313199980554887297863850719734599652806307087278441641 := rfl
  have hBridge19 : (q11EdgeS001G013082E2LogP2 * (q11EdgeS001G013082E2LogY ^ 2)) = q11EdgeS001G013082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 2 q11EdgeS001G013082E2LogP2 q11EdgeS001G013082E2LogP3 q11EdgeS001G013082E2LogP2_exact hBridge19
theorem q11EdgeS001G013082E2LogP4_exact : (q11EdgeS001G013082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082E2LogP4 := by
  have hBridge1 : q11EdgeS001G013082E2LogP4 = N3.frac (223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801) (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321) := rfl
  have hBridge2 : q11EdgeS001G013082E2LogP3 = N3.frac (1828109509083616181349787688729055484442021095733274775824416172180649) (40004553837276990144313199980554887297863850719734599652806307087278441641) := rfl
  have hBridge3 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt4 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge8 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge10 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge9.trans hBridge8
  have hInt11 : (40004553837276990144313199980554887297863850719734599652806307087278441641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1828109509083616181349787688729055484442021095733274775824416172180649 : Int) * (122273985791224224621049 : Int) * (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 : Int) = (223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801 : Int) * 40004553837276990144313199980554887297863850719734599652806307087278441641 * 3420081670965446385279481 := rfl
  have hBridge15 : (q11EdgeS001G013082E2LogP3 * (q11EdgeS001G013082E2LogY ^ 2)) = N3.frac (223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801) (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801 : Int) * 136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 = (223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801 : Int) * 136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 := rfl
  have hBridge19 : (q11EdgeS001G013082E2LogP3 * (q11EdgeS001G013082E2LogY ^ 2)) = q11EdgeS001G013082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 3 q11EdgeS001G013082E2LogP3 q11EdgeS001G013082E2LogP4 q11EdgeS001G013082E2LogP3_exact hBridge19
theorem q11EdgeS001G013082E2LogP5_exact : (q11EdgeS001G013082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082E2LogP5 := by
  have hBridge1 : q11EdgeS001G013082E2LogP5 = N3.frac (27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249) (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401) := rfl
  have hBridge2 : q11EdgeS001G013082E2LogP4 = N3.frac (223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801) (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321) := rfl
  have hBridge3 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt4 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge8 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge10 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge9.trans hBridge8
  have hInt11 : (136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223530236138491977551171966314040981759336187057447397960455830635476305453927232157995880801 : Int) * (122273985791224224621049 : Int) * (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 : Int) = (27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249 : Int) * 136818841334021448602253691082043944187871569681751144893792919186818338370727630951796583933268321 * 3420081670965446385279481 := rfl
  have hBridge15 : (q11EdgeS001G013082E2LogP4 * (q11EdgeS001G013082E2LogY ^ 2)) = N3.frac (27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249) (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249 : Int) * 467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 = (27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249 : Int) * 467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 := rfl
  have hBridge19 : (q11EdgeS001G013082E2LogP4 * (q11EdgeS001G013082E2LogY ^ 2)) = q11EdgeS001G013082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 4 q11EdgeS001G013082E2LogP4 q11EdgeS001G013082E2LogP5 q11EdgeS001G013082E2LogP4_exact hBridge19
theorem q11EdgeS001G013082E2LogP6_exact : (q11EdgeS001G013082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082E2LogP6 := by
  have hBridge1 : q11EdgeS001G013082E2LogP6 = N3.frac (3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201) (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881) := rfl
  have hBridge2 : q11EdgeS001G013082E2LogP5 = N3.frac (27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249) (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401) := rfl
  have hBridge3 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hInt4 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge8 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge10 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge9.trans hBridge8
  have hInt11 : (467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27331932917506963753750638833229315796585361150317284316807447336206266577702216389480772001657451771458907199580249 : Int) * (122273985791224224621049 : Int) * (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 : Int) = (3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201 : Int) * 467931611489216359555472821219923737036315119947307915511868037160177779175156278459741107427002938083538112818723348621401 * 3420081670965446385279481 := rfl
  have hBridge15 : (q11EdgeS001G013082E2LogP5 * (q11EdgeS001G013082E2LogY ^ 2)) = N3.frac (3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201) (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201 : Int) * 1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 = (3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201 : Int) * 1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 := rfl
  have hBridge19 : (q11EdgeS001G013082E2LogP5 * (q11EdgeS001G013082E2LogY ^ 2)) = q11EdgeS001G013082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2LogY ^ 2) 5 q11EdgeS001G013082E2LogP5 q11EdgeS001G013082E2LogP6 q11EdgeS001G013082E2LogP5_exact hBridge19
def q11EdgeS001G013082E2LogPositive : QI := ⟨((-486276341855 : Rat) / 274877906944), ((-1945105365617 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082E2LogPositive_exact : logPos q11EdgeS001G013082E2LogArgument q11EdgeS001G013082E2LogK = q11EdgeS001G013082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082E2LogArgument q11EdgeS001G013082E2LogK q11EdgeS001G013082E2LogDown q11EdgeS001G013082E2LogUp q11EdgeS001G013082E2LogY q11EdgeS001G013082E2LogH0 q11EdgeS001G013082E2LogP6 q11EdgeS001G013082E2LogPositive
    q11EdgeS001G013082E2LogDown_exact q11EdgeS001G013082E2LogUp_exact q11EdgeS001G013082E2LogY_exact q11EdgeS001G013082E2LogH0_exact q11EdgeS001G013082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E2LogDown = N3.frac (749834654283) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082E2LogUp = N3.frac (187458663571) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G013082E2LogY = N3.frac (-349676973493) (1849346282059) := rfl
  have hBridge7 : q11EdgeS001G013082E2LogH0 = N3.frac (1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548) (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465) := rfl
  have hBridge8 : q11EdgeS001G013082E2LogP6 = N3.frac (3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201) (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (749834654283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749834654282 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849346282059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849346282058 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349676973493 : Int) * 1 < (0 : Int) * 1849346282059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349676973492 rfl
  have hBridge16 : q11EdgeS001G013082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082E2LogY) = N3.frac (349676973493) (1849346282059) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349676973493) (1849346282059))
  have hInt18 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349676973493 : Int) * (1641130848134156407755064169756970837286753439796897006173905369109860212674203000442991533850675990538974567448475787721553548 : Int) * (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 : Int) = (-573865668081552018702483673324622343721894098607886125731523765102518970592212625230805017839926240563828528605081808666361974868776103164 : Int) * 1849346282059 * 1621383033810134685859713325527035748830831890617421927248622748760016004841916504863002937234565180459459560916876402973154465 := rfl
  have hBridge22 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0) = N3.frac (-573865668081552018702483673324622343721894098607886125731523765102518970592212625230805017839926240563828528605081808666361974868776103164) (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-573865668081552018702483673324622343721894098607886125731523765102518970592212625230805017839926240563828528605081808666361974868776103164 : Int) * (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 : Int) = (-1147731336163104037404967346649244687443788197215772251463047530205037941184425250461610035679852481127657057210163617332723949737552206328 : Int) * 1 * 2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) = N3.frac (-1147731336163104037404967346649244687443788197215772251463047530205037941184425250461610035679852481127657057210163617332723949737552206328) (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2959627819408080638508772711472302154870586571341360219675723848170387380620125772455591948504972333948229348002554100458123422170051302175705934630852902041979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349676973493 : Int) * (3341984377201940153470622323576957493901152802455905939867131657872316780107580878857263591181472609444577809585225334610943498143890061201 : Int) * (2959627819408080638508772711472302154870586571341360219675723848170387380620125772455591948504972333948229348002554100458123422170051302175705934630852902041979 : Int) = (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093 : Int) * 1849346282059 * 1600364327719593156850068339563757331433251227520405719912664744901214861106771401101122951207255883637157170799644664590157262369985949281442772881 := rfl
  have hBridge32 : ((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) = N3.frac (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093) (2959627819408080638508772711472302154870586571341360219675723848170387380620125772455591948504972333948229348002554100458123422170051302175705934630852902041979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849346282059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349676973493 : Int) * (-349676973493 : Int) * (3420081670965446385279481 : Int) = (122273985791224224621049 : Int) * 1849346282059 * 1849346282059 := rfl
  have hBridge37 : (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) = N3.frac (122273985791224224621049) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082E2LogY ^ 2) = (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogY) := pow_two q11EdgeS001G013082E2LogY
  have hBridge39 : (q11EdgeS001G013082E2LogY ^ 2) = N3.frac (122273985791224224621049) (3420081670965446385279481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3420081670965446385279481 - (122273985791224224621049 : Int) * 1) * (3420081670965446385279481 : Int) = (3297807685174222160658432 : Int) * 1 * 3420081670965446385279481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2)) = N3.frac (3297807685174222160658432) (3420081670965446385279481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2959627819408080638508772711472302154870586571341360219675723848170387380620125772455591948504972333948229348002554100458123422170051302175705934630852902041979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3420081670965446385279481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2853815875497554130911647485823028862654952317204602400505102799223755711871591530379487489559890030963258222463262626312468608424298158440043145352356915314688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3297807685174222160658432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093 : Int) * 3420081670965446385279481 * (2853815875497554130911647485823028862654952317204602400505102799223755711871591530379487489559890030963258222463262626312468608424298158440043145352356915314688 : Int) = (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093 : Int) * 2959627819408080638508772711472302154870586571341360219675723848170387380620125772455591948504972333948229348002554100458123422170051302175705934630852902041979 * (3297807685174222160658432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))) = N3.frac (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093) (2853815875497554130911647485823028862654952317204602400505102799223755711871591530379487489559890030963258222463262626312468608424298158440043145352356915314688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2853815875497554130911647485823028862654952317204602400505102799223755711871591530379487489559890030963258222463262626312468608424298158440043145352356915314688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093 : Int) * (1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 : Int) = (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093 : Int) * 1 * 2853815875497554130911647485823028862654952317204602400505102799223755711871591530379487489559890030963258222463262626312468608424298158440043145352356915314688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2)))) = N3.frac (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093) (1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G013082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G013082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G013082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G013082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((187458663571 : Int) * 1099511627776 - (749834654283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G013082E2LogUp - q11EdgeS001G013082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749834654283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (749834654283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (749834654283 : Int) = (1 : Int) * 1099511627776 * (749834654283 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082E2LogUp - q11EdgeS001G013082E2LogDown) / q11EdgeS001G013082E2LogDown) = N3.frac (1) (749834654283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1147731336163104037404967346649244687443788197215772251463047530205037941184425250461610035679852481127657057210163617332723949737552206328 : Int) * 1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 - (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093 : Int) * 2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435) * (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 : Int) = (-19116147621275075605266333776880802988346554684140414221504929641447377411212987505009725677612152423839008860970488612826354949629263962294501820667218183234607 : Int) * 2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 * 1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) = N3.frac (-19116147621275075605266333776880802988346554684140414221504929641447377411212987505009725677612152423839008860970488612826354949629263962294501820667218183234607) (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19116147621275075605266333776880802988346554684140414221504929641447377411212987505009725677612152423839008860970488612826354949629263962294501820667218183234607 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040) * (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 : Int) = (-8425727138435080535038438477893401791195748888486306955533291924612670007651380346709637616012383881753433366769831803096204175614811029215408657736320773436171097530872805119 : Int) * 49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) + ((q11EdgeS001G013082E2LogK : Rat) * L2.hi)) = N3.frac (-8425727138435080535038438477893401791195748888486306955533291924612670007651380346709637616012383881753433366769831803096204175614811029215408657736320773436171097530872805119) (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5549086424578577476772647889100333899606851727897838000982144331823969439750316864626781229699786171317446543678566217829800071936135308077861671518471779778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1147731336163104037404967346649244687443788197215772251463047530205037941184425250461610035679852481127657057210163617332723949737552206328 : Int) * 1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 + (1168614982480862940553319154195633834540461117666516486636220248671759259496177668664525004904077786205457176174908840655182945068181739630488224745093 : Int) * 2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435) * (5549086424578577476772647889100333899606851727897838000982144331823969439750316864626781229699786171317446543678566217829800071936135308077861671518471779778560 : Int) = (-2124016393274669647956214215349829132739131807367570664983197286323551111576648815586365430121711342283729314065387364509192900418495311946864449614782494564233 : Int) * 2998498685370314474208696758615002338787479913061379007128942863747624450991733230308502475116739651666199936358086000986032663434865243435 * 1426907937748777065455823742911514431327476158602301200252551399611877855935795765189743744779945015481629111231631313156234304212149079220021572676178457657344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) = N3.frac (-2124016393274669647956214215349829132739131807367570664983197286323551111576648815586365430121711342283729314065387364509192900418495311946864449614782494564233) (5549086424578577476772647889100333899606851727897838000982144331823969439750316864626781229699786171317446543678566217829800071936135308077861671518471779778560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5549086424578577476772647889100333899606851727897838000982144331823969439750316864626781229699786171317446543678566217829800071936135308077861671518471779778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749834654283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2124016393274669647956214215349829132739131807367570664983197286323551111576648815586365430121711342283729314065387364509192900418495311946864449614782494564233 : Int) * 749834654283 + (1 : Int) * 5549086424578577476772647889100333899606851727897838000982144331823969439750316864626781229699786171317446543678566217829800071936135308077861671518471779778560) * (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 : Int) = (-19116147539405423110991065098857831533185512404231080044215664065891200030928399955635610912679724257218846021537385134671112937217691118333627047762124807691217 : Int) * 5549086424578577476772647889100333899606851727897838000982144331823969439750316864626781229699786171317446543678566217829800071936135308077861671518471779778560 * 749834654283 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) + ((q11EdgeS001G013082E2LogUp - q11EdgeS001G013082E2LogDown) / q11EdgeS001G013082E2LogDown)) = N3.frac (-19116147539405423110991065098857831533185512404231080044215664065891200030928399955635610912679724257218846021537385134671112937217691118333627047762124807691217) (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19116147539405423110991065098857831533185512404231080044215664065891200030928399955635610912679724257218846021537385134671112937217691118333627047762124807691217 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040) * (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 : Int) = (-8425727130627382047339392129925740329390123932172874244172151777722188205254389938065252639163024954009193092191003026809224877004334818060298186563993368356444734340476258561 : Int) * 49941777821207197290953831001903005096461665551080542008839298986415724957752851781641031067298075541857018893107095960468200647425217772700755043666246018007040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) + ((q11EdgeS001G013082E2LogUp - q11EdgeS001G013082E2LogDown) / q11EdgeS001G013082E2LogDown)) + ((q11EdgeS001G013082E2LogK : Rat) * L2.lo)) = N3.frac (-8425727130627382047339392129925740329390123932172874244172151777722188205254389938065252639163024954009193092191003026809224877004334818060298186563993368356444734340476258561) (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1945105367420 : Int) * 4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 ≤ (-8425727138435080535038438477893401791195748888486306955533291924612670007651380346709637616012383881753433366769831803096204175614811029215408657736320773436171097530872805119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341785506071878979151883966607625110514172171812356092548784091961643023027474685572197380810108895325888505068615889705669159911837529551107771673823396985587629597084614656 rfl
  have hInt115 : (-8425727138435080535038438477893401791195748888486306955533291924612670007651380346709637616012383881753433366769831803096204175614811029215408657736320773436171097530872805119 : Int) * 1099511627776 < ((-1945105367420 : Int)+1) * 4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3421033576303380161907403200169318582309396701696148966582771368626404477368572122827101388883082207832778000087624188311394042700583293803685304237340507014412370402915385343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) + ((q11EdgeS001G013082E2LogK : Rat) * L2.hi))) = N3.frac (-1945105367420) 1099511627776 := root129_rdn_cert (-1945105367420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1945105365617 : Int)-1) * 4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 < (-8425727130627382047339392129925740329390123932172874244172151777722188205254389938065252639163024954009193092191003026809224877004334818060298186563993368356444734340476258561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3397072460046869647107972712561438471594350632418611036303235466721350081398273368074524979827333114034066856410753232177251946010117224002013145380533037119063146512634609663 rfl
  have hInt119 : (-8425727130627382047339392129925740329390123932172874244172151777722188205254389938065252639163024954009193092191003026809224877004334818060298186563993368356444734340476258561 : Int) * 1099511627776 ≤ (-1945105365617 : Int) * 4762819082375259141059287166776943692823568873508505059131555460588047500396046808399298769693191103158666505156240078017063202612420823354793075911163904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1365746622328389493951314454215505221229218241089894022828319993866697418997773440324773789865857989124599648745486845839811256602303599352779930530630866880936853487365390336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) + ((q11EdgeS001G013082E2LogUp - q11EdgeS001G013082E2LogDown) / q11EdgeS001G013082E2LogDown)) + ((q11EdgeS001G013082E2LogK : Rat) * L2.lo))) = N3.frac (-1945105365617) 1099511627776 := root129_rup_cert (-1945105365617 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082E2LogPositive.lo = N3.frac (-486276341855) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G013082E2LogPositive.hi = N3.frac (-1945105365617) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1945105367420 : Int) * 274877906944 = (-486276341855 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) + ((q11EdgeS001G013082E2LogK : Rat) * L2.hi))) = q11EdgeS001G013082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1945105365617 : Int) * 1099511627776 = (-1945105365617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082E2LogY * q11EdgeS001G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E2LogY) * q11EdgeS001G013082E2LogP6) / ((1 : Rat) - (q11EdgeS001G013082E2LogY ^ 2))))) + ((q11EdgeS001G013082E2LogUp - q11EdgeS001G013082E2LogDown) / q11EdgeS001G013082E2LogDown)) + ((q11EdgeS001G013082E2LogK : Rat) * L2.lo))) = q11EdgeS001G013082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082E2LogValue : QI := ⟨((-486276341855 : Rat) / 274877906944), ((-1945105365617 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082E2LogValue_exact : logI q11EdgeS001G013082E2LogArgument = q11EdgeS001G013082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082E2LogArgument q11EdgeS001G013082E2LogK q11EdgeS001G013082E2LogPositive q11EdgeS001G013082E2LogValue q11EdgeS001G013082E2LogK_exact q11EdgeS001G013082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E2LogArgument = N3.frac (1044115831747371225932396464429018218881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (1044115831747371225932396464429018218881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044115831747371225932396464429018218880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082E2LogPositive.lo = N3.frac (-486276341855) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G013082E2LogPositive.hi = N3.frac (-1945105365617) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082E2LogValue.lo = N3.frac (-486276341855) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G013082E2LogValue.hi = N3.frac (-1945105365617) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-486276341855 : Int) * 274877906944 = (-486276341855 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G013082E2LogPositive.lo = q11EdgeS001G013082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1945105365617 : Int) * 1099511627776 = (-1945105365617 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082E2LogPositive.hi = q11EdgeS001G013082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082E2AtanMagnitude : Rat := ((31466832119471036609 : Rat) / 7345359631250000000)
def q11EdgeS001G013082E2AtanReduced : Rat := ((7345359631250000000 : Rat) / 31466832119471036609)
def q11EdgeS001G013082E2AtanRatio : Rat := ((-2085393594471036609 : Rat) / 133212688109134146436)
def q11EdgeS001G013082E2AtanDown : Rat := ((-17212433277 : Rat) / 1099511627776)
def q11EdgeS001G013082E2AtanUp : Rat := ((-4303108319 : Rat) / 274877906944)
def q11EdgeS001G013082E2AtanIndex : Nat := 1
theorem q11EdgeS001G013082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082E2AtanArgument = q11EdgeS001G013082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082E2AtanArgument = N3.frac (31466832119471036609) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (31466832119471036609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31466832119471036609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082E2AtanMagnitude = N3.frac (31466832119471036609) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31466832119471036609 : Int) * 7345359631250000000 = (31466832119471036609 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082E2AtanArgument = q11EdgeS001G013082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082E2AtanMagnitude = q11EdgeS001G013082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G013082E2AtanMagnitude = N3.frac (31466832119471036609) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (31466832119471036609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24121472488221036608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (31466832119471036609 : Int) = (7345359631250000000 : Int) * 1 * (31466832119471036609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082E2AtanMagnitude) = N3.frac (7345359631250000000) (31466832119471036609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082E2AtanReduced = N3.frac (7345359631250000000) (31466832119471036609) := rfl
  have hInt14 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 31466832119471036609 = (7345359631250000000 : Int) * 31466832119471036609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082E2AtanMagnitude) = q11EdgeS001G013082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082E2AtanIndex_exact : atIdx q11EdgeS001G013082E2AtanReduced = q11EdgeS001G013082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G013082E2AtanReduced = N3.frac (7345359631250000000) (31466832119471036609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (31466832119471036609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31466832119471036608 rfl
  have hInt12 : (1 : Int) * 31466832119471036609 ≤ (7345359631250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27296044930528963391 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G013082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (31466832119471036609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31466832119471036608 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7345359631250000000 : Int) * 8 < (3 : Int) * 31466832119471036609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35637619308413109826 rfl
  have hBridge25 : q11EdgeS001G013082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G013082E2AtanIndex]
theorem q11EdgeS001G013082E2AtanRatio_exact : (q11EdgeS001G013082E2AtanReduced - (q11EdgeS001G013082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082E2AtanReduced * ((q11EdgeS001G013082E2AtanIndex : Rat) / 4)) = q11EdgeS001G013082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G013082E2AtanReduced = N3.frac (7345359631250000000) (31466832119471036609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G013082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G013082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G013082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125867328477884146436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 4 - (1 : Int) * 31466832119471036609) * (125867328477884146436 : Int) = (-2085393594471036609 : Int) * 31466832119471036609 * 4 := rfl
  have hBridge16 : (q11EdgeS001G013082E2AtanReduced - ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2085393594471036609) (125867328477884146436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (1 : Int) * (31466832119471036609 : Int) = (1836339907812500000 : Int) * 31466832119471036609 * 4 := rfl
  have hBridge22 : (q11EdgeS001G013082E2AtanReduced * ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1836339907812500000) (31466832119471036609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 31466832119471036609 + (1836339907812500000 : Int) * 1) * (31466832119471036609 : Int) = (33303172027283536609 : Int) * 1 * 31466832119471036609 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082E2AtanReduced * ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33303172027283536609) (31466832119471036609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125867328477884146436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31466832119471036609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133212688109134146436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33303172027283536609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2085393594471036609 : Int) * 31466832119471036609 * (133212688109134146436 : Int) = (-2085393594471036609 : Int) * 125867328477884146436 * (33303172027283536609 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082E2AtanReduced - ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082E2AtanReduced * ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2085393594471036609) (133212688109134146436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082E2AtanRatio = N3.frac (-2085393594471036609) (133212688109134146436) := rfl
  have hInt35 : (133212688109134146436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (133212688109134146436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2085393594471036609 : Int) * 133212688109134146436 = (-2085393594471036609 : Int) * 133212688109134146436 := rfl
  have hBridge38 : ((q11EdgeS001G013082E2AtanReduced - ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082E2AtanReduced * ((q11EdgeS001G013082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082E2AtanDown_exact : rdn q11EdgeS001G013082E2AtanRatio = q11EdgeS001G013082E2AtanDown := by
  have hBridge1 : q11EdgeS001G013082E2AtanRatio = N3.frac (-2085393594471036609) (133212688109134146436) := rfl
  have hInt2 : 0 < (133212688109134146436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-17212433277 : Int) * 133212688109134146436 ≤ (-2085393594471036609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117789694124320099188 rfl
  have hInt4 : (-2085393594471036609 : Int) * 1099511627776 < ((-17212433277 : Int)+1) * 133212688109134146436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15422993984814047247 rfl
  have hBridge5 : (rdn q11EdgeS001G013082E2AtanRatio) = N3.frac (-17212433277) 1099511627776 := root129_rdn_cert (-17212433277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17212433277 : Int) * 1099511627776 = (-17212433277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082E2AtanRatio) = q11EdgeS001G013082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082E2AtanUp_exact : rup q11EdgeS001G013082E2AtanRatio = q11EdgeS001G013082E2AtanUp := by
  have hBridge1 : q11EdgeS001G013082E2AtanRatio = N3.frac (-2085393594471036609) (133212688109134146436) := rfl
  have hInt2 : 0 < (133212688109134146436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-17212433276 : Int)-1) * 133212688109134146436 < (-2085393594471036609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117789694124320099187 rfl
  have hInt4 : (-2085393594471036609 : Int) * 1099511627776 ≤ (-17212433276 : Int) * 133212688109134146436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15422993984814047248 rfl
  have hBridge5 : (rup q11EdgeS001G013082E2AtanRatio) = N3.frac (-17212433276) 1099511627776 := root129_rup_cert (-17212433276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082E2AtanUp = N3.frac (-4303108319) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17212433276 : Int) * 274877906944 = (-4303108319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082E2AtanRatio) = q11EdgeS001G013082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082E2AtanH0 : Rat := ((994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G013082E2AtanH1 : Rat := ((822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G013082E2AtanH2 : Rat := ((136023413748423942004822700125585255392140015816936806687618052752406563157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G013082E2AtanH3 : Rat := ((16073454317109343171462443357926817280756897197111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G013082E2AtanH4 : Rat := ((13295517605027084329139375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G013082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082E2AtanP1 : Rat := ((296267859315176958729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082E2AtanP2 : Rat := ((87774644463197486636880897735661769295441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082E2AtanP3 : Rat := ((26004806017262269155519656615271200052233382543551327464854489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082E2AtanP4 : Rat := ((7704388210640725197045867765019693639415455264510989498825282984052658477543384481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082E2AtanP5 : Rat := ((2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082E2AtanP6 : Rat := ((676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082E2AtanH6_exact : hsum (-q11EdgeS001G013082E2AtanDown ^ 2) 6 0 = q11EdgeS001G013082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge8 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (-296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082E2AtanH5_exact : hsum (-q11EdgeS001G013082E2AtanDown ^ 2) 5 1 = q11EdgeS001G013082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge8 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (-296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-296267859315176958729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH6)) = q11EdgeS001G013082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E2AtanDown ^ 2) 5 0 q11EdgeS001G013082E2AtanH6 q11EdgeS001G013082E2AtanH5 q11EdgeS001G013082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7923855845f3fe69 : q11EdgeS001G013082E2AtanH4 = N3.frac (13295517605027084329139375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanH4_exact : hsum (-q11EdgeS001G013082E2AtanDown ^ 2) 4 2 = q11EdgeS001G013082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge8 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (-296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E2AtanH4 = N3.frac (13295517605027084329139375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7923855845f3fe69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-296267859315176958729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-296267859315176958729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH5) = N3.frac (-296267859315176958729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-296267859315176958729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295517605027084329139375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH5)) = N3.frac (13295517605027084329139375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295517605027084329139375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295517605027084329139375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH5)) = q11EdgeS001G013082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E2AtanDown ^ 2) 4 1 q11EdgeS001G013082E2AtanH5 q11EdgeS001G013082E2AtanH4 q11EdgeS001G013082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c90a3791ff8e98ae : q11EdgeS001G013082E2AtanH3 = N3.frac (16073454317109343171462443357926817280756897197111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanH3_exact : hsum (-q11EdgeS001G013082E2AtanDown ^ 2) 3 3 = q11EdgeS001G013082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge8 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (-296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E2AtanH3 = N3.frac (16073454317109343171462443357926817280756897197111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c90a3791ff8e98ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E2AtanH4 = N3.frac (13295517605027084329139375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7923855845f3fe69
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-296267859315176958729 : Int) * (13295517605027084329139375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-437670504369846968298543136042276494051539375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH4) = N3.frac (-437670504369846968298543136042276494051539375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-437670504369846968298543136042276494051539375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073454317109343171462443357926817280756897197111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH4)) = N3.frac (16073454317109343171462443357926817280756897197111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073454317109343171462443357926817280756897197111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073454317109343171462443357926817280756897197111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH4)) = q11EdgeS001G013082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E2AtanDown ^ 2) 3 2 q11EdgeS001G013082E2AtanH4 q11EdgeS001G013082E2AtanH3 q11EdgeS001G013082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af5d25d0ab411407 : q11EdgeS001G013082E2AtanH2 = N3.frac (136023413748423942004822700125585255392140015816936806687618052752406563157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanH2_exact : hsum (-q11EdgeS001G013082E2AtanDown ^ 2) 2 4 = q11EdgeS001G013082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge8 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (-296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E2AtanH2 = N3.frac (136023413748423942004822700125585255392140015816936806687618052752406563157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af5d25d0ab411407
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E2AtanH3 = N3.frac (16073454317109343171462443357926817280756897197111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c90a3791ff8e98ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-296267859315176958729 : Int) * (16073454317109343171462443357926817280756897197111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4762047902330274618241486323894065315248848497170617549124949425031919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH3) = N3.frac (-4762047902330274618241486323894065315248848497170617549124949425031919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4762047902330274618241486323894065315248848497170617549124949425031919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136023413748423942004822700125585255392140015816936806687618052752406563157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH3)) = N3.frac (136023413748423942004822700125585255392140015816936806687618052752406563157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136023413748423942004822700125585255392140015816936806687618052752406563157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136023413748423942004822700125585255392140015816936806687618052752406563157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH3)) = q11EdgeS001G013082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E2AtanDown ^ 2) 2 3 q11EdgeS001G013082E2AtanH3 q11EdgeS001G013082E2AtanH2 q11EdgeS001G013082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07e0ddf76a13b180 : q11EdgeS001G013082E2AtanH1 = N3.frac (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanH1_exact : hsum (-q11EdgeS001G013082E2AtanDown ^ 2) 1 5 = q11EdgeS001G013082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge8 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (-296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E2AtanH1 = N3.frac (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07e0ddf76a13b180
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E2AtanH2 = N3.frac (136023413748423942004822700125585255392140015816936806687618052752406563157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af5d25d0ab411407
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-296267859315176958729 : Int) * (136023413748423942004822700125585255392140015816936806687618052752406563157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-40299365607988171783273692998855668413441455070009442131761581439288995771733259074562520947453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH2) = N3.frac (-40299365607988171783273692998855668413441455070009442131761581439288995771733259074562520947453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-40299365607988171783273692998855668413441455070009442131761581439288995771733259074562520947453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH2)) = N3.frac (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH2)) = q11EdgeS001G013082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E2AtanDown ^ 2) 1 4 q11EdgeS001G013082E2AtanH2 q11EdgeS001G013082E2AtanH1 q11EdgeS001G013082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_203d1d4f93c849e1 : q11EdgeS001G013082E2AtanH0 = N3.frac (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanH0_exact : hsum (-q11EdgeS001G013082E2AtanDown ^ 2) 0 6 = q11EdgeS001G013082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge8 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (-296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E2AtanH0 = N3.frac (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_203d1d4f93c849e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E2AtanH1 = N3.frac (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07e0ddf76a13b180
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-296267859315176958729 : Int) * (822234110732726417206733535796280997116800916742101288103215734267236727438231411981616715907739401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-81200513280901007747521411659826240750248160170796178105338839807904041085206558758337671803826200546854185986888060443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH1) = N3.frac (-81200513280901007747521411659826240750248160170796178105338839807904041085206558758337671803826200546854185986888060443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-81200513280901007747521411659826240750248160170796178105338839807904041085206558758337671803826200546854185986888060443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH1)) = N3.frac (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082E2AtanDown ^ 2)) * q11EdgeS001G013082E2AtanH1)) = q11EdgeS001G013082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E2AtanDown ^ 2) 0 5 q11EdgeS001G013082E2AtanH1 q11EdgeS001G013082E2AtanH0 q11EdgeS001G013082E2AtanH1_exact hBridge33
theorem q11EdgeS001G013082E2AtanP0_exact : (q11EdgeS001G013082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6fe7732cae3bb8b8 : q11EdgeS001G013082E2AtanP1 = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanP1_exact : (q11EdgeS001G013082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G013082E2AtanP1 = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fe7732cae3bb8b8
  have hBridge2 : q11EdgeS001G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge10 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (296267859315176958729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E2AtanP0 * (q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296267859315176958729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (296267859315176958729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E2AtanP0 * (q11EdgeS001G013082E2AtanDown ^ 2)) = q11EdgeS001G013082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2AtanDown ^ 2) 0 q11EdgeS001G013082E2AtanP0 q11EdgeS001G013082E2AtanP1 q11EdgeS001G013082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b59065840457dc42 : q11EdgeS001G013082E2AtanP2 = N3.frac (87774644463197486636880897735661769295441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanP2_exact : (q11EdgeS001G013082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G013082E2AtanP2 = N3.frac (87774644463197486636880897735661769295441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b59065840457dc42
  have hBridge2 : q11EdgeS001G013082E2AtanP1 = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fe7732cae3bb8b8
  have hBridge3 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge10 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296267859315176958729 : Int) * (296267859315176958729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (87774644463197486636880897735661769295441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E2AtanP1 * (q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (87774644463197486636880897735661769295441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87774644463197486636880897735661769295441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (87774644463197486636880897735661769295441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E2AtanP1 * (q11EdgeS001G013082E2AtanDown ^ 2)) = q11EdgeS001G013082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2AtanDown ^ 2) 1 q11EdgeS001G013082E2AtanP1 q11EdgeS001G013082E2AtanP2 q11EdgeS001G013082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_255dd3379b4c7f92 : q11EdgeS001G013082E2AtanP3 = N3.frac (26004806017262269155519656615271200052233382543551327464854489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanP3_exact : (q11EdgeS001G013082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G013082E2AtanP3 = N3.frac (26004806017262269155519656615271200052233382543551327464854489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_255dd3379b4c7f92
  have hBridge2 : q11EdgeS001G013082E2AtanP2 = N3.frac (87774644463197486636880897735661769295441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b59065840457dc42
  have hBridge3 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge10 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87774644463197486636880897735661769295441 : Int) * (296267859315176958729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (26004806017262269155519656615271200052233382543551327464854489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E2AtanP2 * (q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (26004806017262269155519656615271200052233382543551327464854489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26004806017262269155519656615271200052233382543551327464854489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (26004806017262269155519656615271200052233382543551327464854489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E2AtanP2 * (q11EdgeS001G013082E2AtanDown ^ 2)) = q11EdgeS001G013082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2AtanDown ^ 2) 2 q11EdgeS001G013082E2AtanP2 q11EdgeS001G013082E2AtanP3 q11EdgeS001G013082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6b12adc591064a6 : q11EdgeS001G013082E2AtanP4 = N3.frac (7704388210640725197045867765019693639415455264510989498825282984052658477543384481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanP4_exact : (q11EdgeS001G013082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G013082E2AtanP4 = N3.frac (7704388210640725197045867765019693639415455264510989498825282984052658477543384481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6b12adc591064a6
  have hBridge2 : q11EdgeS001G013082E2AtanP3 = N3.frac (26004806017262269155519656615271200052233382543551327464854489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_255dd3379b4c7f92
  have hBridge3 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge10 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26004806017262269155519656615271200052233382543551327464854489 : Int) * (296267859315176958729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7704388210640725197045867765019693639415455264510989498825282984052658477543384481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E2AtanP3 * (q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (7704388210640725197045867765019693639415455264510989498825282984052658477543384481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7704388210640725197045867765019693639415455264510989498825282984052658477543384481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7704388210640725197045867765019693639415455264510989498825282984052658477543384481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E2AtanP3 * (q11EdgeS001G013082E2AtanDown ^ 2)) = q11EdgeS001G013082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2AtanDown ^ 2) 3 q11EdgeS001G013082E2AtanP3 q11EdgeS001G013082E2AtanP4 q11EdgeS001G013082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4234fc5251ef87c4 : q11EdgeS001G013082E2AtanP5 = N3.frac (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanP5_exact : (q11EdgeS001G013082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G013082E2AtanP5 = N3.frac (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4234fc5251ef87c4
  have hBridge2 : q11EdgeS001G013082E2AtanP4 = N3.frac (7704388210640725197045867765019693639415455264510989498825282984052658477543384481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6b12adc591064a6
  have hBridge3 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge10 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7704388210640725197045867765019693639415455264510989498825282984052658477543384481 : Int) * (296267859315176958729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E2AtanP4 * (q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E2AtanP4 * (q11EdgeS001G013082E2AtanDown ^ 2)) = q11EdgeS001G013082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2AtanDown ^ 2) 4 q11EdgeS001G013082E2AtanP4 q11EdgeS001G013082E2AtanP5 q11EdgeS001G013082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0e46801c9aa5605 : q11EdgeS001G013082E2AtanP6 = N3.frac (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanP6_exact : (q11EdgeS001G013082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G013082E2AtanP6 = N3.frac (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0e46801c9aa5605
  have hBridge2 : q11EdgeS001G013082E2AtanP5 = N3.frac (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4234fc5251ef87c4
  have hBridge3 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17212433277 : Int) * (-17212433277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (296267859315176958729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E2AtanDown ^ 2) = (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanDown) := pow_two q11EdgeS001G013082E2AtanDown
  have hBridge10 : (q11EdgeS001G013082E2AtanDown ^ 2) = N3.frac (296267859315176958729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2282562602499614317433438371615455584681138394789218292375975520392620879446488805939119442875116084649 : Int) * (296267859315176958729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E2AtanP5 * (q11EdgeS001G013082E2AtanDown ^ 2)) = N3.frac (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E2AtanP5 * (q11EdgeS001G013082E2AtanDown ^ 2)) = q11EdgeS001G013082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E2AtanDown ^ 2) 5 q11EdgeS001G013082E2AtanP5 q11EdgeS001G013082E2AtanP6 q11EdgeS001G013082E2AtanP5_exact hBridge19
def q11EdgeS001G013082E2AtanSeries : QI := ⟨((-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849 : Rat) / (385 * 2 ^ 520)), ((-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS001G013082E2AtanShifted : QI := ⟨((28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247 : Rat) / (36716461181640625 * 2 ^ 520)), ((28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS001G013082E2AtanPositive : QI := ⟨((169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031 : Rat) / (36716461181640625 * 2 ^ 520)), ((169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS001G013082E2AtanValue : QI := ⟨((1474962964929 : Rat) / 1099511627776), ((1474962964931 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_32447bf7269e3427 : q11EdgeS001G013082E2AtanSeries.lo = N3.frac (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bacf17a92f4bd6d : q11EdgeS001G013082E2AtanSeries.hi = N3.frac (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanSeries_exact : atser q11EdgeS001G013082E2AtanRatio = q11EdgeS001G013082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082E2AtanRatio q11EdgeS001G013082E2AtanDown q11EdgeS001G013082E2AtanUp q11EdgeS001G013082E2AtanH0 q11EdgeS001G013082E2AtanP6 q11EdgeS001G013082E2AtanSeries
    q11EdgeS001G013082E2AtanDown_exact q11EdgeS001G013082E2AtanUp_exact q11EdgeS001G013082E2AtanH0_exact q11EdgeS001G013082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E2AtanDown = N3.frac (-17212433277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082E2AtanUp = N3.frac (-4303108319) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G013082E2AtanH0 = N3.frac (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_203d1d4f93c849e1
  have hBridge7 : q11EdgeS001G013082E2AtanP6 = N3.frac (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0e46801c9aa5605
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17212433277 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17212433276 rfl
  have hBridge11 : q11EdgeS001G013082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-17212433277 : Int) * (994085002550178906009781359809499745376186482079080256261698513428341430435398653373655123341049238902275867023520896889317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-17110621778061329264106215965079343798036099087495525148432547113075415392144036380089689760117015339777056084589678027322565716601809 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanH0) = N3.frac (-17110621778061329264106215965079343798036099087495525148432547113075415392144036380089689760117015339777056084589678027322565716601809) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G013082E2AtanDown) = N3.frac (17212433277) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17212433277) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17212433277 : Int) * (676249935995439921316130935331093708238283479778478180245085052853487319294207712400499088439317785509073931803501943451121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11639906901897030221916033748182052356485959612698434418068905979430668940117144982272396061261079446474332529227825476592247323353517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G013082E2AtanDown) * q11EdgeS001G013082E2AtanP6) = N3.frac (11639906901897030221916033748182052356485959612698434418068905979430668940117144982272396061261079446474332529227825476592247323353517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11639906901897030221916033748182052356485959612698434418068905979430668940117144982272396061261079446474332529227825476592247323353517 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (895377453992079247839694903706311719729689200976802647543761998417743764624395767867107389327775342036487117632909652045557486411809 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G013082E2AtanDown) * q11EdgeS001G013082E2AtanP6) / (13 : Rat)) = N3.frac (895377453992079247839694903706311719729689200976802647543761998417743764624395767867107389327775342036487117632909652045557486411809) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-17110621778061329264106215965079343798036099087495525148432547113075415392144036380089689760117015339777056084589678027322565716601809 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (895377453992079247839694903706311719729689200976802647543761998417743764624395767867107389327775342036487117632909652045557486411809 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanH0) - (((-q11EdgeS001G013082E2AtanDown) * q11EdgeS001G013082E2AtanP6) / (13 : Rat))) = N3.frac (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-17110621778061329264106215965079343798036099087495525148432547113075415392144036380089689760117015339777056084589678027322565716601809 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (895377453992079247839694903706311719729689200976802647543761998417743764624395767867107389327775342036487117632909652045557486411809 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-20685472457158716054997286289938502771804744486782574559143286314476969886738760550699852364639179011028108005799513344625983381034293640568761580430496525919 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanH0) + (((-q11EdgeS001G013082E2AtanDown) * q11EdgeS001G013082E2AtanP6) / (13 : Rat))) = N3.frac (-20685472457158716054997286289938502771804744486782574559143286314476969886738760550699852364639179011028108005799513344625983381034293640568761580430496525919) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-4303108319 : Int) * 1099511627776 - (-17212433277 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS001G013082E2AtanUp - q11EdgeS001G013082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-20685472457158716054997286289938502771804744486782574559143286314476969886738760550699852364639179011028108005799513344625983381034293640568761580430496525919 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanH0) + (((-q11EdgeS001G013082E2AtanDown) * q11EdgeS001G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G013082E2AtanUp - q11EdgeS001G013082E2AtanDown)) = N3.frac (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G013082E2AtanSeries.lo = N3.frac (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32447bf7269e3427
  have hBridge53 : q11EdgeS001G013082E2AtanSeries.hi = N3.frac (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bacf17a92f4bd6d
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanH0) - (((-q11EdgeS001G013082E2AtanDown) * q11EdgeS001G013082E2AtanP6) / (13 : Rat))) = q11EdgeS001G013082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G013082E2AtanDown * q11EdgeS001G013082E2AtanH0) + (((-q11EdgeS001G013082E2AtanDown) * q11EdgeS001G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G013082E2AtanUp - q11EdgeS001G013082E2AtanDown)) = q11EdgeS001G013082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f9bd64a4d56a00db : q11EdgeS001G013082E2AtanShifted.lo = N3.frac (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8b418adb9678cdf : q11EdgeS001G013082E2AtanShifted.hi = N3.frac (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanShifted_exact : atanS q11EdgeS001G013082E2AtanReduced = q11EdgeS001G013082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082E2AtanReduced q11EdgeS001G013082E2AtanRatio q11EdgeS001G013082E2AtanIndex q11EdgeS001G013082E2AtanSeries q11EdgeS001G013082E2AtanShifted
    q11EdgeS001G013082E2AtanIndex_exact q11EdgeS001G013082E2AtanRatio_exact q11EdgeS001G013082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G013082E2AtanSeries.lo = N3.frac (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32447bf7269e3427
  have hBridge9 : q11EdgeS001G013082E2AtanSeries.hi = N3.frac (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bacf17a92f4bd6d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-20685472457158716054997975730578076672825581051858428419167478175161722024777369247438634027337939795769365678489295731639351476114870981000836659695033618849 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G013082E2AtanSeries.lo) = N3.frac (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-20685472455956842863125629280856587838334375459069364274217272421396194457282992431254242600892861161348663596902979976144241831219546169932235590587574808159 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G013082E2AtanSeries.hi) = N3.frac (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G013082E2AtanShifted.lo = N3.frac (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9bd64a4d56a00db
  have hBridge21 : q11EdgeS001G013082E2AtanShifted.hi = N3.frac (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8b418adb9678cdf
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G013082E2AtanSeries.lo) = q11EdgeS001G013082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G013082E2AtanSeries.hi) = q11EdgeS001G013082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G013082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ff1b1218a7e6d767 : q11EdgeS001G013082E2AtanPositive.lo = N3.frac (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4792415bf41c57c : q11EdgeS001G013082E2AtanPositive.hi = N3.frac (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E2AtanPositive_exact : atanP q11EdgeS001G013082E2AtanMagnitude = q11EdgeS001G013082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082E2AtanMagnitude q11EdgeS001G013082E2AtanReduced q11EdgeS001G013082E2AtanShifted q11EdgeS001G013082E2AtanPositive
    q11EdgeS001G013082E2AtanReduced_exact q11EdgeS001G013082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E2AtanMagnitude = N3.frac (31466832119471036609) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (31466832119471036609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24121472488221036608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082E2AtanShifted.lo = N3.frac (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9bd64a4d56a00db
  have hBridge24 : q11EdgeS001G013082E2AtanShifted.hi = N3.frac (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8b418adb9678cdf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (28900847537658059800827084684482699536873191234416631382617604999420122805486087962566691983599204005272201168960363746838153486966252372373549868058912954677365081989674449 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082E2AtanShifted.hi) = N3.frac (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (28900847537543440241108447833279565612888736373687852492618316598358044315218215605391739900769425695022120340938267517364908941527386239502599833489425409801472347377011247 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082E2AtanShifted.lo) = N3.frac (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082E2AtanPositive.lo = N3.frac (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff1b1218a7e6d767
  have hBridge46 : q11EdgeS001G013082E2AtanPositive.hi = N3.frac (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4792415bf41c57c
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082E2AtanShifted.hi) = q11EdgeS001G013082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082E2AtanShifted.lo) = q11EdgeS001G013082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082E2AtanValue_exact : atanI q11EdgeS001G013082E2AtanArgument = q11EdgeS001G013082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082E2AtanArgument q11EdgeS001G013082E2AtanMagnitude q11EdgeS001G013082E2AtanPositive q11EdgeS001G013082E2AtanValue
    q11EdgeS001G013082E2AtanMagnitude_exact q11EdgeS001G013082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E2AtanArgument = N3.frac (31466832119471036609) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (31466832119471036609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31466832119471036609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082E2AtanPositive.lo = N3.frac (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff1b1218a7e6d767
  have hBridge10 : q11EdgeS001G013082E2AtanPositive.hi = N3.frac (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4792415bf41c57c
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1474962964929 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112601417632096212576572572166711048178423545159174394920240545164980557610571688992061802164041524074847397473688123122357050523913441359304557683268228294640659804828205056 rfl
  have hInt13 : (169059605269696614814326493331460877018079225978676758001038654202909938341391703940070965689049405836494267429311884923334745790467355280678619123211300243130198334524394031 : Int) * 1099511627776 < ((1474962964929 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13424120771905249418935231161151519181917173613483599474866172506720593551008281370944096390505785975461739865222939611497813853103146273248590628922747705359340195171794943 rfl
  have hBridge14 : (rdn q11EdgeS001G013082E2AtanPositive.lo) = N3.frac (1474962964929) 1099511627776 := root129_rdn_cert (1474962964929 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1474962964931 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112601418602134319770893896584345622641619087644353794077071237051100674344840343459436165866911596538682391899704017821665302044567499352358253371835232167635189131995250687 rfl
  have hInt17 : (169059605269811234374675257874684018252041219856044849727839646197835306803635109885604423527687083998559377750106717703059536022600776727218843479665870726168856810698012113 : Int) * 1099511627776 ≤ (1474962964931 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13424119801867142224613906743516944718721631128304200318035480620600476816739626903569732687635713511626745439207044912189562332449088280194894940355743832364810868004749312 rfl
  have hBridge18 : (rup q11EdgeS001G013082E2AtanPositive.hi) = N3.frac (1474962964931) 1099511627776 := root129_rup_cert (1474962964931 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082E2AtanValue.lo = N3.frac (1474962964929) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082E2AtanValue.hi = N3.frac (1474962964931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1474962964929 : Int) * 1099511627776 = (1474962964929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082E2AtanPositive.lo) = q11EdgeS001G013082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1474962964931 : Int) * 1099511627776 = (1474962964931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082E2AtanPositive.hi) = q11EdgeS001G013082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082E2 : EV := ⟨⟨((-347364319981 : Rat) / 549755813888), ((-347364319799 : Rat) / 549755813888)⟩, ⟨((-486276341855 : Rat) / 549755813888), ((-1945105365617 : Rat) / 2199023255552)⟩, ⟨((1474962964929 : Rat) / 1099511627776), ((1474962964931 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082E2AtU_exact : edge q11EdgeS001G013082E2U q11EdgeS001G013082Y = q11EdgeS001G013082E2 := by
  refine q11Edge082_exact q11EdgeS001G013082E2U q11EdgeS001G013082Y q11EdgeS001G013082E2LogArgument q11EdgeS001G013082E2AtanArgument q11EdgeS001G013082E2LogValue q11EdgeS001G013082E2AtanValue q11EdgeS001G013082E2
    q11EdgeS001G013082E2LogArgument_exact q11EdgeS001G013082E2AtanArgument_exact q11EdgeS001G013082E2LogValue_exact q11EdgeS001G013082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E2U = N3.frac (31466832119471036609) (78256693740363205000) := rfl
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
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (31466832119471036609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31466832119471036609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082E2LogValue.lo = N3.frac (-486276341855) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G013082E2LogValue.hi = N3.frac (-1945105365617) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-486276341855 : Int) * (549755813888 : Int) = (-486276341855 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.lo) = N3.frac (-486276341855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1945105365617 : Int) * (2199023255552 : Int) = (-1945105365617 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.hi) = N3.frac (-1945105365617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082E2AtanValue.lo = N3.frac (1474962964929) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082E2AtanValue.hi = N3.frac (1474962964931) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-486276341855 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1036032155743 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1036032155743) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43022072359417328721503191040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31466832119471036609 : Int) * (-1036032155743 : Int) * (43022072359417328721503191040000 : Int) = (-32600649915138651782873142595487 : Int) * 78256693740363205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.lo) - (1 : Rat))) = N3.frac (-32600649915138651782873142595487) (43022072359417328721503191040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1474962964929 : Int) * (1075551808985433218037579776 : Int) = (135426667752228576530390625 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.lo) = N3.frac (135426667752228576530390625) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43022072359417328721503191040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43022072359417328721503191040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32600649915138651782873142595487 : Int) * 1075551808985433218037579776 + (135426667752228576530390625 : Int) * 43022072359417328721503191040000) * (43022072359417328721503191040000 : Int) = (-27183583205049508721657517595487 : Int) * 43022072359417328721503191040000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.lo)) = N3.frac (-27183583205049508721657517595487) (43022072359417328721503191040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1945105365617 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4144128621169 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4144128621169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31466832119471036609 : Int) * (-4144128621169 : Int) * (172088289437669314886012764160000 : Int) = (-130402599603819908820086291375921 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.hi) - (1 : Rat))) = N3.frac (-130402599603819908820086291375921) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1474962964931 : Int) * (1075551808985433218037579776 : Int) = (135426667752412210521171875 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.hi) = N3.frac (135426667752412210521171875) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130402599603819908820086291375921 : Int) * 1075551808985433218037579776 + (135426667752412210521171875 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-108734332763433955136698791375921 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.hi)) = N3.frac (-108734332763433955136698791375921) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43022072359417328721503191040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-694728639962 : Int) * 43022072359417328721503191040000 ≤ (-27183583205049508721657517595487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36432708246226099260991459033088 rfl
  have hInt80 : (-27183583205049508721657517595487 : Int) * 1099511627776 < ((-694728639962 : Int)+1) * 43022072359417328721503191040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6589364113191229460511732006911 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.lo))) = N3.frac (-694728639962) 1099511627776 := root129_rdn_cert (-694728639962 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-694728639598 : Int)-1) * 172088289437669314886012764160000 < (-108734332763433955136698791375921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90447492164562697475694530658303 rfl
  have hInt84 : (-108734332763433955136698791375921 : Int) * 1099511627776 ≤ (-694728639598 : Int) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81640797273106617410318233501696 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.hi))) = N3.frac (-694728639598) 1099511627776 := root129_rup_cert (-694728639598 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082E2.g.lo = N3.frac (-347364319981) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-694728639962 : Int) * 549755813888 = (-347364319981 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.lo))) = q11EdgeS001G013082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082E2.g.hi = N3.frac (-347364319799) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-694728639598 : Int) * 549755813888 = (-347364319799 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E2AtanValue.hi))) = q11EdgeS001G013082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082E2.l.lo = N3.frac (-486276341855) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-486276341855 : Int) * 549755813888 = (-486276341855 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.lo) = q11EdgeS001G013082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082E2.l.hi = N3.frac (-1945105365617) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1945105365617 : Int) * 2199023255552 = (-1945105365617 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E2LogValue.hi) = q11EdgeS001G013082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082E2.a.lo = N3.frac (1474962964929) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1474962964929 : Int) * 1099511627776 = (1474962964929 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082E2AtanValue.lo = q11EdgeS001G013082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082E2.a.hi = N3.frac (1474962964931) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1474962964931 : Int) * 1099511627776 = (1474962964931 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082E2AtanValue.hi = q11EdgeS001G013082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082E2_exact : edge (q11EdgeS001G013082X - 2) q11EdgeS001G013082Y = q11EdgeS001G013082E2 := by
  rw [q11EdgeS001G013082E2U_exact]
  exact q11EdgeS001G013082E2AtU_exact

end Li2Lean.P0.Q11Data
end
