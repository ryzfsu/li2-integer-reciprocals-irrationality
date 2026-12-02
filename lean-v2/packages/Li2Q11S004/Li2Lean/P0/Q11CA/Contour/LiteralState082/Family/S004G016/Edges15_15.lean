/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G016.Coordinates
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
def q11EdgeS004G016082E2U : Rat := ((599689705283941 : Rat) / 5390721366076250)
def q11EdgeS004G016082E2LogArgument : Rat := ((7960996404839107319766080503553 : Rat) / 14529938423335495482160407031250)
def q11EdgeS004G016082E2AtanArgument : Rat := ((599689705283941 : Rat) / 3944916357421875)
theorem q11EdgeS004G016082E2U_exact : q11EdgeS004G016082X - 2 = q11EdgeS004G016082E2U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 1 - (2 : Int) * 5390721366076250) * (5390721366076250 : Int) = (599689705283941 : Int) * 5390721366076250 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082X - (2 : Rat)) = N3.frac (599689705283941) (5390721366076250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082E2U = N3.frac (599689705283941) (5390721366076250) := rfl
  have hInt9 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (599689705283941 : Int) * 5390721366076250 = (599689705283941 : Int) * 5390721366076250 := rfl
  have hBridge12 : (q11EdgeS004G016082X - (2 : Rat)) = q11EdgeS004G016082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082E2LogArgument_exact : q11EdgeS004G016082E2U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082E2LogArgument := by
  have hBridge1 : q11EdgeS004G016082E2U = N3.frac (599689705283941) (5390721366076250) := rfl
  have hInt2 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (599689705283941 : Int) * (599689705283941 : Int) * (29059876846670990964320814062500 : Int) = (359627742623540014135432491481 : Int) * 5390721366076250 * 5390721366076250 := rfl
  have hBridge6 : (q11EdgeS004G016082E2U * q11EdgeS004G016082E2U) = N3.frac (359627742623540014135432491481) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2U ^ 2) = (q11EdgeS004G016082E2U * q11EdgeS004G016082E2U) := pow_two q11EdgeS004G016082E2U
  have hBridge8 : (q11EdgeS004G016082E2U ^ 2) = N3.frac (359627742623540014135432491481) (29059876846670990964320814062500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((359627742623540014135432491481 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 29059876846670990964320814062500) * (14529938423335495482160407031250 : Int) = (7960996404839107319766080503553 : Int) * 29059876846670990964320814062500 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082E2U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (7960996404839107319766080503553) (14529938423335495482160407031250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082E2LogArgument = N3.frac (7960996404839107319766080503553) (14529938423335495482160407031250) := rfl
  have hInt23 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7960996404839107319766080503553 : Int) * 14529938423335495482160407031250 = (7960996404839107319766080503553 : Int) * 14529938423335495482160407031250 := rfl
  have hBridge26 : ((q11EdgeS004G016082E2U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082E2AtanArgument_exact : q11EdgeS004G016082E2U / q11EdgeS004G016082Y = q11EdgeS004G016082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G016082E2U = N3.frac (599689705283941) (5390721366076250) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (599689705283941 : Int) * 8625154185722 * (3944916357421875 : Int) = (599689705283941 : Int) * 5390721366076250 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082E2U / q11EdgeS004G016082Y) = N3.frac (599689705283941) (3944916357421875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082E2AtanArgument = N3.frac (599689705283941) (3944916357421875) := rfl
  have hInt10 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (599689705283941 : Int) * 3944916357421875 = (599689705283941 : Int) * 3944916357421875 := rfl
  have hBridge13 : (q11EdgeS004G016082E2U / q11EdgeS004G016082Y) = q11EdgeS004G016082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082E2LogK : Int := -1
def q11EdgeS004G016082E2LogDown : Rat := ((1204851371117 : Rat) / 1099511627776)
def q11EdgeS004G016082E2LogUp : Rat := ((602425685559 : Rat) / 549755813888)
def q11EdgeS004G016082E2LogY : Rat := ((105339743341 : Rat) / 2304362998893)
theorem q11EdgeS004G016082E2LogK_exact : logRed q11EdgeS004G016082E2LogArgument = q11EdgeS004G016082E2LogK := by
  have hBridge1 : q11EdgeS004G016082E2LogArgument = N3.frac (7960996404839107319766080503553) (14529938423335495482160407031250) := rfl
  have hInt2 : (14529938423335495482160407031250 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4696765457472193130902182463033 : Int) * 7960996404839107319766080503553 + (2573371739914446582168740825493 : Int) * 14529938423335495482160407031250 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082E2LogArgument.num = (7960996404839107319766080503553 : Int) ∧ q11EdgeS004G016082E2LogArgument.den = (14529938423335495482160407031250 : Nat) := N3.canonical hInt2 (-4696765457472193130902182463033) (2573371739914446582168740825493) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 102 ≤ 7960996404839107319766080503553 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7960996404839107319766080503553 : Nat) < 2 ^ (102 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7960996404839107319766080503553 = 102 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 103 ≤ 14529938423335495482160407031250 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (14529938423335495482160407031250 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 14529938423335495482160407031250 = 103 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7960996404839107319766080503553 : Int) * 2 * (7264969211667747741080203515625 : Int) = (7960996404839107319766080503553 : Int) * 14529938423335495482160407031250 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G016082E2LogArgument / pow2z (-1 : Int)) = N3.frac (7960996404839107319766080503553) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (7264969211667747741080203515625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7264969211667747741080203515624 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7960996404839107319766080503553 : Int) * 3 ≤ (4 : Int) * 7264969211667747741080203515625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5176887632153669005022572551841 rfl
  have hBridge43 : (q11EdgeS004G016082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (7264969211667747741080203515625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7264969211667747741080203515624 rfl
  have hInt46 : (2 : Int) * 7264969211667747741080203515625 ≤ (7960996404839107319766080503553 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9353050791181826477137834479409 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (102 : Int) - 103 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G016082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7960996404839107319766080503553 : Int) - (Nat.log2 14529938423335495482160407031250 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G016082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G016082E2LogDown_exact : rdn (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK) = q11EdgeS004G016082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G016082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G016082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G016082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G016082E2LogArgument = N3.frac (7960996404839107319766080503553) (14529938423335495482160407031250) := rfl
  have hInt11 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7960996404839107319766080503553 : Int) * 2 * (7264969211667747741080203515625 : Int) = (7960996404839107319766080503553 : Int) * 14529938423335495482160407031250 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK) = N3.frac (7960996404839107319766080503553) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (7264969211667747741080203515625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1204851371117 : Int) * 7264969211667747741080203515625 ≤ (7960996404839107319766080503553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2854312450997001546831798285003 rfl
  have hInt19 : (7960996404839107319766080503553 : Int) * 1099511627776 < ((1204851371117 : Int)+1) * 7264969211667747741080203515625 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4410656760670746194248405230621 rfl
  have hBridge20 : (rdn (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK)) = N3.frac (1204851371117) 1099511627776 := root129_rdn_cert (1204851371117 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G016082E2LogDown = N3.frac (1204851371117) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1204851371117 : Int) * 1099511627776 = (1204851371117 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK)) = q11EdgeS004G016082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G016082E2LogUp_exact : rup (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK) = q11EdgeS004G016082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G016082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G016082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G016082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G016082E2LogArgument = N3.frac (7960996404839107319766080503553) (14529938423335495482160407031250) := rfl
  have hInt18 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7960996404839107319766080503553 : Int) * 2 * (7264969211667747741080203515625 : Int) = (7960996404839107319766080503553 : Int) * 14529938423335495482160407031250 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK) = N3.frac (7960996404839107319766080503553) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (7264969211667747741080203515625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1204851371118 : Int)-1) * 7264969211667747741080203515625 < (7960996404839107319766080503553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2854312450997001546831798285002 rfl
  have hInt26 : (7960996404839107319766080503553 : Int) * 1099511627776 ≤ (1204851371118 : Int) * 7264969211667747741080203515625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4410656760670746194248405230622 rfl
  have hBridge27 : (rup (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK)) = N3.frac (1204851371118) 1099511627776 := root129_rup_cert (1204851371118 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G016082E2LogUp = N3.frac (602425685559) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1204851371118 : Int) * 549755813888 = (602425685559 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G016082E2LogArgument / pow2z q11EdgeS004G016082E2LogK)) = q11EdgeS004G016082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G016082E2LogY_exact : logCoordinate q11EdgeS004G016082E2LogDown = q11EdgeS004G016082E2LogY := by
  have hBridge1 : q11EdgeS004G016082E2LogDown = N3.frac (1204851371117) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1204851371117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (105339743341 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082E2LogDown - (1 : Rat)) = N3.frac (105339743341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1204851371117 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2304362998893 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082E2LogDown + (1 : Rat)) = N3.frac (2304362998893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105339743341 : Int) * 1099511627776 * (2304362998893 : Int) = (105339743341 : Int) * 1099511627776 * (2304362998893 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082E2LogDown - (1 : Rat)) / (q11EdgeS004G016082E2LogDown + (1 : Rat))) = N3.frac (105339743341) (2304362998893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082E2LogDown = ((q11EdgeS004G016082E2LogDown - (1 : Rat)) / (q11EdgeS004G016082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082E2LogDown = N3.frac (105339743341) (2304362998893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt23 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105339743341 : Int) * 2304362998893 = (105339743341 : Int) * 2304362998893 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082E2LogDown = q11EdgeS004G016082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082E2LogH0 : Rat := ((77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628 : Rat) / 77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565)
def q11EdgeS004G016082E2LogH1 : Rat := ((4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623 : Rat) / 14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685)
def q11EdgeS004G016082E2LogH2 : Rat := ((549826420113179942785958076630577717818783246265023525879816219815171077088 : Rat) / 2745028094615103056674158694981088627153356586499785589693540451178725220565)
def q11EdgeS004G016082E2LogH3 : Rat := ((103557486628661837474644958551900812336710156045965 : Rat) / 723724113665781885445723759922676399246253757457759)
def q11EdgeS004G016082E2LogH4 : Rat := ((2167068344114180492446684 : Rat) / 19470325712446181170493313)
def q11EdgeS004G016082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082E2LogP1 : Rat := ((11096461527147753842281 : Rat) / 5310088830667140319225449)
def q11EdgeS004G016082E2LogP2 : Rat := ((123131458423470261381696916044082798623282961 : Rat) / 28197043389575917614768458178805573996607289251601)
def q11EdgeS004G016082E2LogP3 : Rat := ((1366323491177630975338364624766598902199069451442231081554028674041 : Rat) / 149728805160823803091317746998968470572001268354533759437829479155203193849)
def q11EdgeS004G016082E2LogP4 : Rat := ((15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521 : Rat) / 795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201)
def q11EdgeS004G016082E2LogP5 : Rat := ((168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401 : Rat) / 4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249)
def q11EdgeS004G016082E2LogP6 : Rat := ((1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681 : Rat) / 22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801)
theorem q11EdgeS004G016082E2LogH6_exact : hsum (q11EdgeS004G016082E2LogY ^ 2) 6 0 = q11EdgeS004G016082E2LogH6 := by
  have hBridge1 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt2 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge6 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge8 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082E2LogH5_exact : hsum (q11EdgeS004G016082E2LogY ^ 2) 5 1 = q11EdgeS004G016082E2LogH5 := by
  have hBridge1 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt2 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge6 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge8 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11096461527147753842281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5310088830667140319225449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH6)) = q11EdgeS004G016082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 5 0 q11EdgeS004G016082E2LogH6 q11EdgeS004G016082E2LogH5 q11EdgeS004G016082E2LogH6_exact hBridge32
theorem q11EdgeS004G016082E2LogH4_exact : hsum (q11EdgeS004G016082E2LogY ^ 2) 4 2 = q11EdgeS004G016082E2LogH4 := by
  have hBridge1 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt2 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge6 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge8 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E2LogH4 = N3.frac (2167068344114180492446684) (19470325712446181170493313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58410977137338543511479939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11096461527147753842281 : Int) * (1 : Int) * (58410977137338543511479939 : Int) = (11096461527147753842281 : Int) * 5310088830667140319225449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH5) = N3.frac (11096461527147753842281) (58410977137338543511479939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58410977137338543511479939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19470325712446181170493313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58410977137338543511479939 + (11096461527147753842281 : Int) * 9) * (19470325712446181170493313 : Int) = (2167068344114180492446684 : Int) * 9 * 58410977137338543511479939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH5)) = N3.frac (2167068344114180492446684) (19470325712446181170493313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19470325712446181170493313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19470325712446181170493313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2167068344114180492446684 : Int) * 19470325712446181170493313 = (2167068344114180492446684 : Int) * 19470325712446181170493313 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH5)) = q11EdgeS004G016082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 4 1 q11EdgeS004G016082E2LogH5 q11EdgeS004G016082E2LogH4 q11EdgeS004G016082E2LogH5_exact hBridge32
theorem q11EdgeS004G016082E2LogH3_exact : hsum (q11EdgeS004G016082E2LogY ^ 2) 3 3 = q11EdgeS004G016082E2LogH3 := by
  have hBridge1 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt2 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge6 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge8 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E2LogH3 = N3.frac (103557486628661837474644958551900812336710156045965) (723724113665781885445723759922676399246253757457759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E2LogH4 = N3.frac (2167068344114180492446684) (19470325712446181170493313) := rfl
  have hInt19 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19470325712446181170493313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103389159095111697920817679988953771320893393922537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11096461527147753842281 : Int) * (2167068344114180492446684 : Int) * (103389159095111697920817679988953771320893393922537 : Int) = (24046790507162793403896937563863002259537446204 : Int) * 5310088830667140319225449 * 19470325712446181170493313 := rfl
  have hBridge23 : ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH4) = N3.frac (24046790507162793403896937563863002259537446204) (103389159095111697920817679988953771320893393922537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103389159095111697920817679988953771320893393922537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (723724113665781885445723759922676399246253757457759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103389159095111697920817679988953771320893393922537 + (24046790507162793403896937563863002259537446204 : Int) * 7) * (723724113665781885445723759922676399246253757457759 : Int) = (103557486628661837474644958551900812336710156045965 : Int) * 7 * 103389159095111697920817679988953771320893393922537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH4)) = N3.frac (103557486628661837474644958551900812336710156045965) (723724113665781885445723759922676399246253757457759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (723724113665781885445723759922676399246253757457759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (723724113665781885445723759922676399246253757457759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103557486628661837474644958551900812336710156045965 : Int) * 723724113665781885445723759922676399246253757457759 = (103557486628661837474644958551900812336710156045965 : Int) * 723724113665781885445723759922676399246253757457759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH4)) = q11EdgeS004G016082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 3 2 q11EdgeS004G016082E2LogH4 q11EdgeS004G016082E2LogH3 q11EdgeS004G016082E2LogH4_exact hBridge32
theorem q11EdgeS004G016082E2LogH2_exact : hsum (q11EdgeS004G016082E2LogY ^ 2) 2 4 = q11EdgeS004G016082E2LogH2 := by
  have hBridge1 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt2 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge6 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge8 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E2LogH2 = N3.frac (549826420113179942785958076630577717818783246265023525879816219815171077088) (2745028094615103056674158694981088627153356586499785589693540451178725220565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E2LogH3 = N3.frac (103557486628661837474644958551900812336710156045965) (723724113665781885445723759922676399246253757457759) := rfl
  have hInt19 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (723724113665781885445723759922676399246253757457759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (549005618923020611334831738996217725430671317299957117938708090235745044113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11096461527147753842281 : Int) * (103557486628661837474644958551900812336710156045965 : Int) * (549005618923020611334831738996217725430671317299957117938708090235745044113 : Int) = (164160238031866290225267526871998477622385793013281588221625915885206595 : Int) * 5310088830667140319225449 * 723724113665781885445723759922676399246253757457759 := rfl
  have hBridge23 : ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH3) = N3.frac (164160238031866290225267526871998477622385793013281588221625915885206595) (549005618923020611334831738996217725430671317299957117938708090235745044113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (549005618923020611334831738996217725430671317299957117938708090235745044113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2745028094615103056674158694981088627153356586499785589693540451178725220565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 549005618923020611334831738996217725430671317299957117938708090235745044113 + (164160238031866290225267526871998477622385793013281588221625915885206595 : Int) * 5) * (2745028094615103056674158694981088627153356586499785589693540451178725220565 : Int) = (549826420113179942785958076630577717818783246265023525879816219815171077088 : Int) * 5 * 549005618923020611334831738996217725430671317299957117938708090235745044113 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH3)) = N3.frac (549826420113179942785958076630577717818783246265023525879816219815171077088) (2745028094615103056674158694981088627153356586499785589693540451178725220565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2745028094615103056674158694981088627153356586499785589693540451178725220565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2745028094615103056674158694981088627153356586499785589693540451178725220565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (549826420113179942785958076630577717818783246265023525879816219815171077088 : Int) * 2745028094615103056674158694981088627153356586499785589693540451178725220565 = (549826420113179942785958076630577717818783246265023525879816219815171077088 : Int) * 2745028094615103056674158694981088627153356586499785589693540451178725220565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH3)) = q11EdgeS004G016082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 2 3 q11EdgeS004G016082E2LogH3 q11EdgeS004G016082E2LogH2 q11EdgeS004G016082E2LogH3_exact hBridge32
theorem q11EdgeS004G016082E2LogH1_exact : hsum (q11EdgeS004G016082E2LogY ^ 2) 1 5 = q11EdgeS004G016082E2LogH1 := by
  have hBridge1 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt2 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge6 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge8 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E2LogH1 = N3.frac (4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623) (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E2LogH2 = N3.frac (549826420113179942785958076630577717818783246265023525879816219815171077088) (2745028094615103056674158694981088627153356586499785589693540451178725220565) := rfl
  have hInt19 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2745028094615103056674158694981088627153356586499785589693540451178725220565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11096461527147753842281 : Int) * (549826420113179942785958076630577717818783246265023525879816219815171077088 : Int) * (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) = (6101127717395279186911774628601892490955543142152509423783236977379221795333979607671093244757728 : Int) * 5310088830667140319225449 * 2745028094615103056674158694981088627153356586499785589693540451178725220565 := rfl
  have hBridge23 : ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH2) = N3.frac (6101127717395279186911774628601892490955543142152509423783236977379221795333979607671093244757728) (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 + (6101127717395279186911774628601892490955543142152509423783236977379221795333979607671093244757728 : Int) * 3) * (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) = (4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623 : Int) * 3 * 14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH2)) = N3.frac (4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623) (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623 : Int) * 14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 = (4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623 : Int) * 14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH2)) = q11EdgeS004G016082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 1 4 q11EdgeS004G016082E2LogH2 q11EdgeS004G016082E2LogH1 q11EdgeS004G016082E2LogH2_exact hBridge32
theorem q11EdgeS004G016082E2LogH0_exact : hsum (q11EdgeS004G016082E2LogY ^ 2) 0 6 = q11EdgeS004G016082E2LogH0 := by
  have hBridge1 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt2 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge6 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge8 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E2LogH0 = N3.frac (77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628) (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E2LogH1 = N3.frac (4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623) (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685) := rfl
  have hInt19 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11096461527147753842281 : Int) * (4864882136078448882476462744700871712536793235239017203479765708232996214332364132870628387406810623 : Int) * (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) = (53982977457102891706086002845646594062602434674320990765793364183601744631104814977206178170975753530424668584375977351063 : Int) * 5310088830667140319225449 * 14576343025083160809868652910216809460137513076290594082167947413766850977611090459788871882486158685 := rfl
  have hBridge23 : ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH1) = N3.frac (53982977457102891706086002845646594062602434674320990765793364183601744631104814977206178170975753530424668584375977351063) (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 + (53982977457102891706086002845646594062602434674320990765793364183601744631104814977206178170975753530424668584375977351063 : Int) * 1) * (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) = (77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628 : Int) * 1 * 77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH1)) = N3.frac (77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628) (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628 : Int) * 77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 = (77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628 : Int) * 77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082E2LogY ^ 2) * q11EdgeS004G016082E2LogH1)) = q11EdgeS004G016082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 0 5 q11EdgeS004G016082E2LogH1 q11EdgeS004G016082E2LogH0 q11EdgeS004G016082E2LogH1_exact hBridge32
theorem q11EdgeS004G016082E2LogP0_exact : (q11EdgeS004G016082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082E2LogP0 := by
  have hBridge1 : q11EdgeS004G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082E2LogP1_exact : (q11EdgeS004G016082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082E2LogP1 := by
  have hBridge1 : q11EdgeS004G016082E2LogP1 = N3.frac (11096461527147753842281) (5310088830667140319225449) := rfl
  have hBridge2 : q11EdgeS004G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt4 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge8 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge10 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11096461527147753842281 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 1 * 5310088830667140319225449 := rfl
  have hBridge15 : (q11EdgeS004G016082E2LogP0 * (q11EdgeS004G016082E2LogY ^ 2)) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11096461527147753842281 : Int) * 5310088830667140319225449 = (11096461527147753842281 : Int) * 5310088830667140319225449 := rfl
  have hBridge19 : (q11EdgeS004G016082E2LogP0 * (q11EdgeS004G016082E2LogY ^ 2)) = q11EdgeS004G016082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 0 q11EdgeS004G016082E2LogP0 q11EdgeS004G016082E2LogP1 q11EdgeS004G016082E2LogP0_exact hBridge19
theorem q11EdgeS004G016082E2LogP2_exact : (q11EdgeS004G016082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082E2LogP2 := by
  have hBridge1 : q11EdgeS004G016082E2LogP2 = N3.frac (123131458423470261381696916044082798623282961) (28197043389575917614768458178805573996607289251601) := rfl
  have hBridge2 : q11EdgeS004G016082E2LogP1 = N3.frac (11096461527147753842281) (5310088830667140319225449) := rfl
  have hBridge3 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt4 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge8 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge10 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge9.trans hBridge8
  have hInt11 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28197043389575917614768458178805573996607289251601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11096461527147753842281 : Int) * (11096461527147753842281 : Int) * (28197043389575917614768458178805573996607289251601 : Int) = (123131458423470261381696916044082798623282961 : Int) * 5310088830667140319225449 * 5310088830667140319225449 := rfl
  have hBridge15 : (q11EdgeS004G016082E2LogP1 * (q11EdgeS004G016082E2LogY ^ 2)) = N3.frac (123131458423470261381696916044082798623282961) (28197043389575917614768458178805573996607289251601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28197043389575917614768458178805573996607289251601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28197043389575917614768458178805573996607289251601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123131458423470261381696916044082798623282961 : Int) * 28197043389575917614768458178805573996607289251601 = (123131458423470261381696916044082798623282961 : Int) * 28197043389575917614768458178805573996607289251601 := rfl
  have hBridge19 : (q11EdgeS004G016082E2LogP1 * (q11EdgeS004G016082E2LogY ^ 2)) = q11EdgeS004G016082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 1 q11EdgeS004G016082E2LogP1 q11EdgeS004G016082E2LogP2 q11EdgeS004G016082E2LogP1_exact hBridge19
theorem q11EdgeS004G016082E2LogP3_exact : (q11EdgeS004G016082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082E2LogP3 := by
  have hBridge1 : q11EdgeS004G016082E2LogP3 = N3.frac (1366323491177630975338364624766598902199069451442231081554028674041) (149728805160823803091317746998968470572001268354533759437829479155203193849) := rfl
  have hBridge2 : q11EdgeS004G016082E2LogP2 = N3.frac (123131458423470261381696916044082798623282961) (28197043389575917614768458178805573996607289251601) := rfl
  have hBridge3 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt4 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge8 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge10 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge9.trans hBridge8
  have hInt11 : (28197043389575917614768458178805573996607289251601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149728805160823803091317746998968470572001268354533759437829479155203193849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123131458423470261381696916044082798623282961 : Int) * (11096461527147753842281 : Int) * (149728805160823803091317746998968470572001268354533759437829479155203193849 : Int) = (1366323491177630975338364624766598902199069451442231081554028674041 : Int) * 28197043389575917614768458178805573996607289251601 * 5310088830667140319225449 := rfl
  have hBridge15 : (q11EdgeS004G016082E2LogP2 * (q11EdgeS004G016082E2LogY ^ 2)) = N3.frac (1366323491177630975338364624766598902199069451442231081554028674041) (149728805160823803091317746998968470572001268354533759437829479155203193849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149728805160823803091317746998968470572001268354533759437829479155203193849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149728805160823803091317746998968470572001268354533759437829479155203193849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1366323491177630975338364624766598902199069451442231081554028674041 : Int) * 149728805160823803091317746998968470572001268354533759437829479155203193849 = (1366323491177630975338364624766598902199069451442231081554028674041 : Int) * 149728805160823803091317746998968470572001268354533759437829479155203193849 := rfl
  have hBridge19 : (q11EdgeS004G016082E2LogP2 * (q11EdgeS004G016082E2LogY ^ 2)) = q11EdgeS004G016082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 2 q11EdgeS004G016082E2LogP2 q11EdgeS004G016082E2LogP3 q11EdgeS004G016082E2LogP2_exact hBridge19
theorem q11EdgeS004G016082E2LogP4_exact : (q11EdgeS004G016082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082E2LogP4 := by
  have hBridge1 : q11EdgeS004G016082E2LogP4 = N3.frac (15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521) (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201) := rfl
  have hBridge2 : q11EdgeS004G016082E2LogP3 = N3.frac (1366323491177630975338364624766598902199069451442231081554028674041) (149728805160823803091317746998968470572001268354533759437829479155203193849) := rfl
  have hBridge3 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt4 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge8 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge10 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge9.trans hBridge8
  have hInt11 : (149728805160823803091317746998968470572001268354533759437829479155203193849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1366323491177630975338364624766598902199069451442231081554028674041 : Int) * (11096461527147753842281 : Int) * (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 : Int) = (15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521 : Int) * 149728805160823803091317746998968470572001268354533759437829479155203193849 * 5310088830667140319225449 := rfl
  have hBridge15 : (q11EdgeS004G016082E2LogP3 * (q11EdgeS004G016082E2LogY ^ 2)) = N3.frac (15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521) (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521 : Int) * 795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 = (15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521 : Int) * 795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 := rfl
  have hBridge19 : (q11EdgeS004G016082E2LogP3 * (q11EdgeS004G016082E2LogY ^ 2)) = q11EdgeS004G016082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 3 q11EdgeS004G016082E2LogP3 q11EdgeS004G016082E2LogP4 q11EdgeS004G016082E2LogP3_exact hBridge19
theorem q11EdgeS004G016082E2LogP5_exact : (q11EdgeS004G016082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082E2LogP5 := by
  have hBridge1 : q11EdgeS004G016082E2LogP5 = N3.frac (168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401) (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249) := rfl
  have hBridge2 : q11EdgeS004G016082E2LogP4 = N3.frac (15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521) (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201) := rfl
  have hBridge3 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt4 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge8 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge10 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge9.trans hBridge8
  have hInt11 : (795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15161356053490785586465933847905721000268643663762020911301239152557470121691405472927521 : Int) * (11096461527147753842281 : Int) * (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 : Int) = (168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401 : Int) * 795073255913626953265562886011825970552955258706759677209160768023646416960604934170302102681063201 * 5310088830667140319225449 := rfl
  have hBridge15 : (q11EdgeS004G016082E2LogP4 * (q11EdgeS004G016082E2LogY ^ 2)) = N3.frac (168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401) (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401 : Int) * 4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 = (168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401 : Int) * 4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 := rfl
  have hBridge19 : (q11EdgeS004G016082E2LogP4 * (q11EdgeS004G016082E2LogY ^ 2)) = q11EdgeS004G016082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 4 q11EdgeS004G016082E2LogP4 q11EdgeS004G016082E2LogP5 q11EdgeS004G016082E2LogP4_exact hBridge19
theorem q11EdgeS004G016082E2LogP6_exact : (q11EdgeS004G016082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082E2LogP6 := by
  have hBridge1 : q11EdgeS004G016082E2LogP6 = N3.frac (1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681) (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801) := rfl
  have hBridge2 : q11EdgeS004G016082E2LogP5 = N3.frac (168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401) (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249) := rfl
  have hBridge3 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hInt4 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge8 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge10 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge9.trans hBridge8
  have hInt11 : (4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168237404146949204920318928972442378280619802422238871860548963396626278042027527535046238637184720153178315401 : Int) * (11096461527147753842281 : Int) * (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 : Int) = (1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681 : Int) * 4221909615789107355080231697195017332612414745604188138364318556586422821540739367125074560444927523066920527921644136602249 * 5310088830667140319225449 := rfl
  have hBridge15 : (q11EdgeS004G016082E2LogP5 * (q11EdgeS004G016082E2LogY ^ 2)) = N3.frac (1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681) (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681 : Int) * 22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 = (1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681 : Int) * 22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 := rfl
  have hBridge19 : (q11EdgeS004G016082E2LogP5 * (q11EdgeS004G016082E2LogY ^ 2)) = q11EdgeS004G016082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2LogY ^ 2) 5 q11EdgeS004G016082E2LogP5 q11EdgeS004G016082E2LogP6 q11EdgeS004G016082E2LogP5_exact hBridge19
def q11EdgeS004G016082E2LogPositive : QI := ⟨((-661528945681 : Rat) / 1099511627776), ((-661528945679 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082E2LogPositive_exact : logPos q11EdgeS004G016082E2LogArgument q11EdgeS004G016082E2LogK = q11EdgeS004G016082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082E2LogArgument q11EdgeS004G016082E2LogK q11EdgeS004G016082E2LogDown q11EdgeS004G016082E2LogUp q11EdgeS004G016082E2LogY q11EdgeS004G016082E2LogH0 q11EdgeS004G016082E2LogP6 q11EdgeS004G016082E2LogPositive
    q11EdgeS004G016082E2LogDown_exact q11EdgeS004G016082E2LogUp_exact q11EdgeS004G016082E2LogY_exact q11EdgeS004G016082E2LogH0_exact q11EdgeS004G016082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E2LogDown = N3.frac (1204851371117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082E2LogUp = N3.frac (602425685559) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082E2LogY = N3.frac (105339743341) (2304362998893) := rfl
  have hBridge7 : q11EdgeS004G016082E2LogH0 = N3.frac (77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628) (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565) := rfl
  have hBridge8 : q11EdgeS004G016082E2LogP6 = N3.frac (1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681) (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1204851371117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204851371116 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2304362998893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2304362998892 rfl
  have hInt15 : (0 : Int) * 2304362998893 ≤ (105339743341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105339743341 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G016082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105339743341 : Int) * (77455659266924071068177000451420964358623539437417770194111633568268020139544659878936906452994647009757301013814518481725628 : Int) * (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 : Int) = (8159159267485729856856608940311925524284112324378579444040239229583593243397853476254353857690982796854727211496100472244478652302043148 : Int) * 2304362998893 * 77401676289466968176470914448575317764560937002743449203345840204084418394913555063959700274823671256226876345230142504374565 := rfl
  have hBridge21 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0) = N3.frac (8159159267485729856856608940311925524284112324378579444040239229583593243397853476254353857690982796854727211496100472244478652302043148) (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8159159267485729856856608940311925524284112324378579444040239229583593243397853476254353857690982796854727211496100472244478652302043148 : Int) * (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 : Int) = (16318318534971459713713217880623851048568224648757158888080478459167186486795706952508707715381965593709454422992200944488957304604086296 : Int) * 1 * 178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) = N3.frac (16318318534971459713713217880623851048568224648757158888080478459167186486795706952508707715381965593709454422992200944488957304604086296) (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (51660857547383732938527217940267804800115614692879723397481207363492299131337356819544834556715222505579741861746665085700507014033886923969622614028526284675293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105339743341 : Int) * (1866839882543829829699651284083667646018891139848550289050485345470185656454346509500895519996454765415645603141243908301628627269681 : Int) * (51660857547383732938527217940267804800115614692879723397481207363492299131337356819544834556715222505579741861746665085700507014033886923969622614028526284675293 : Int) = (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221 : Int) * 2304362998893 * 22418715094887936730700919907650714378717656684350585974109680652237392985985346429807549007908987975130216702062919329499804810175380722930271434801 := rfl
  have hBridge31 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) = N3.frac (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221) (51660857547383732938527217940267804800115614692879723397481207363492299131337356819544834556715222505579741861746665085700507014033886923969622614028526284675293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2304362998893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (105339743341 : Int) * (105339743341 : Int) * (5310088830667140319225449 : Int) = (11096461527147753842281 : Int) * 2304362998893 * 2304362998893 := rfl
  have hBridge36 : (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) = N3.frac (11096461527147753842281) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G016082E2LogY ^ 2) = (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogY) := pow_two q11EdgeS004G016082E2LogY
  have hBridge38 : (q11EdgeS004G016082E2LogY ^ 2) = N3.frac (11096461527147753842281) (5310088830667140319225449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5310088830667140319225449 - (11096461527147753842281 : Int) * 1) * (5310088830667140319225449 : Int) = (5298992369139992565383168 : Int) * 1 * 5310088830667140319225449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2)) = N3.frac (5298992369139992565383168) (5310088830667140319225449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (51660857547383732938527217940267804800115614692879723397481207363492299131337356819544834556715222505579741861746665085700507014033886923969622614028526284675293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5310088830667140319225449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (51552902155955378458823241582079388363962673590912565233742235934695803786670751621334708755129792910862283541841025183654832548533168667317171914142490847870976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5298992369139992565383168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221 : Int) * 5310088830667140319225449 * (51552902155955378458823241582079388363962673590912565233742235934695803786670751621334708755129792910862283541841025183654832548533168667317171914142490847870976 : Int) = (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221 : Int) * 51660857547383732938527217940267804800115614692879723397481207363492299131337356819544834556715222505579741861746665085700507014033886923969622614028526284675293 * (5298992369139992565383168 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))) = N3.frac (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221) (51552902155955378458823241582079388363962673590912565233742235934695803786670751621334708755129792910862283541841025183654832548533168667317171914142490847870976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51552902155955378458823241582079388363962673590912565233742235934695803786670751621334708755129792910862283541841025183654832548533168667317171914142490847870976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221 : Int) * (25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 : Int) = (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221 : Int) * 1 * 51552902155955378458823241582079388363962673590912565233742235934695803786670751621334708755129792910862283541841025183654832548533168667317171914142490847870976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2)))) = N3.frac (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221) (25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G016082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G016082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G016082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G016082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((602425685559 : Int) * 1099511627776 - (1204851371117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G016082E2LogUp - q11EdgeS004G016082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1204851371117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1204851371117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1204851371117 : Int) = (1 : Int) * 1099511627776 * (1204851371117 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G016082E2LogUp - q11EdgeS004G016082E2LogDown) / q11EdgeS004G016082E2LogDown) = N3.frac (1) (1204851371117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16318318534971459713713217880623851048568224648757158888080478459167186486795706952508707715381965593709454422992200944488957304604086296 : Int) * 25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 - (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221 : Int) * 178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545) * (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) = (129705968091014191079427556066048320074522904608883111993408941976511196404204791478389823604729159622470767105442071466070066029883336912668214061074134464866437 : Int) * 178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 * 25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) = N3.frac (129705968091014191079427556066048320074522904608883111993408941976511196404204791478389823604729159622470767105442071466070066029883336912668214061074134464866437) (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G016082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((129705968091014191079427556066048320074522904608883111993408941976511196404204791478389823604729159622470767105442071466070066029883336912668214061074134464866437 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840) * (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 : Int) = (-81345760663392421111748519972139882119934812498940325811730008164745843709973375905730184257729268752817256156334725125496157493691855568359789366266721296956096040773462069387 : Int) * 1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) + ((q11EdgeS004G016082E2LogK : Rat) * L2.hi)) = N3.frac (-81345760663392421111748519972139882119934812498940325811730008164745843709973375905730184257729268752817256156334725125496157493691855568359789366266721296956096040773462069387) (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16318318534971459713713217880623851048568224648757158888080478459167186486795706952508707715381965593709454422992200944488957304604086296 : Int) * 25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 + (196652434085909620443741005382574628201575633109065225059509488883311074018520461394703552086083278218800471020713776671973298808886350130944221 : Int) * 178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545) * (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) = (129705968091014212711195305516106568886033496692092214166728583973685952950248568642607965641979913039861496574602675534121878308398770829731083038572648868730747 : Int) * 178361558893741315535597112060109062675324057709083945574532632102100737519836733324682061348590111362782929374880414757638317974752356545 * 25776451077977689229411620791039694181981336795456282616871117967347901893335375810667354377564896455431141770920512591827416274266584333658585957071245423935488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) = N3.frac (129705968091014212711195305516106568886033496692092214166728583973685952950248568642607965641979913039861496574602675534121878308398770829731083038572648868730747) (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1204851371117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((129705968091014212711195305516106568886033496692092214166728583973685952950248568642607965641979913039861496574602675534121878308398770829731083038572648868730747 : Int) * 1204851371117 + (1 : Int) * 1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840) * (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) = (129705968092190876358906839938085816993753507869641625127208633476448850745366631849845360464465390625407829017245338968175800774131848346886426897864358133094267 : Int) * 1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 * 1204851371117 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) + ((q11EdgeS004G016082E2LogUp - q11EdgeS004G016082E2LogDown) / q11EdgeS004G016082E2LogDown)) = N3.frac (129705968092190876358906839938085816993753507869641625127208633476448850745366631849845360464465390625407829017245338968175800774131848346886426897864358133094267) (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G016082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((129705968092190876358906839938085816993753507869641625127208633476448850745366631849845360464465390625407829017245338968175800774131848346886426897864358133094267 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840) * (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 : Int) = (-81345760663280203658660046777891084719760839186155587622623194254863512826461856296311346570821531338216524649742037823178114019337193662425577565512661905306940211569005883253 : Int) * 1417704809288772907617639143507183180008973523750095543927911488204134604133445669586704490766069305048712797400628192550507895084662138351222227638918498316451840 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) + ((q11EdgeS004G016082E2LogUp - q11EdgeS004G016082E2LogDown) / q11EdgeS004G016082E2LogDown)) + ((q11EdgeS004G016082E2LogK : Rat) * L2.lo)) = N3.frac (-81345760663280203658660046777891084719760839186155587622623194254863512826461856296311346570821531338216524649742037823178114019337193662425577565512661905306940211569005883253) (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-661528945681 : Int) * 135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 ≤ (-81345760663392421111748519972139882119934812498940325811730008164745843709973375905730184257729268752817256156334725125496157493691855568359789366266721296956096040773462069387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135092683120215644097877657395043379620764471574811027014469706209080152493477265984160608006523272331084022807583606334364273707880779269465041814467261706981854025306171506688 rfl
  have hInt114 : (-81345760663392421111748519972139882119934812498940325811730008164745843709973375905730184257729268752817256156334725125496157493691855568359789366266721296956096040773462069387 : Int) * 1099511627776 < ((-661528945681 : Int)+1) * 135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110183366216708694637061948827086612391115025501734666887819445153265411705159475386863112982543656380195084169418010128437844230096656669280126805330677018145974693828493311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) + ((q11EdgeS004G016082E2LogK : Rat) * L2.hi))) = N3.frac (-661528945681) 1099511627776 := root129_rdn_cert (-661528945681 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-661528945679 : Int)-1) * 135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 < (-81345760663280203658660046777891084719760839186155587622623194254863512826461856296311346570821531338216524649742037823178114019337193662425577565512661905306940211569005883253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123274211143967371656400409046895176117139562769321738920952782905633899187744807014474145543845544277674296105708780533100385483633714357974745825138296187852514354373351964671 rfl
  have hInt118 : (-81345760663280203658660046777891084719760839186155587622623194254863512826461856296311346570821531338216524649742037823178114019337193662425577565512661905306940211569005883253 : Int) * 1099511627776 ≤ (-661528945679 : Int) * 135202866486432352792514719343870466233155586600312761681357525654233417905182425459547471119505815987464217891753024344492711552110875926134321941272592384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11928655342464981136114310296975290116016023830991022760404742748599518717437618445073325575660271709789921786044243811392326068477161568159576116134296196147485645626648035328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) + ((q11EdgeS004G016082E2LogUp - q11EdgeS004G016082E2LogDown) / q11EdgeS004G016082E2LogDown)) + ((q11EdgeS004G016082E2LogK : Rat) * L2.lo))) = N3.frac (-661528945679) 1099511627776 := root129_rup_cert (-661528945679 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G016082E2LogPositive.lo = N3.frac (-661528945681) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G016082E2LogPositive.hi = N3.frac (-661528945679) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-661528945681 : Int) * 1099511627776 = (-661528945681 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) + ((q11EdgeS004G016082E2LogK : Rat) * L2.hi))) = q11EdgeS004G016082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-661528945679 : Int) * 1099511627776 = (-661528945679 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E2LogY * q11EdgeS004G016082E2LogP6) / ((1 : Rat) - (q11EdgeS004G016082E2LogY ^ 2))))) + ((q11EdgeS004G016082E2LogUp - q11EdgeS004G016082E2LogDown) / q11EdgeS004G016082E2LogDown)) + ((q11EdgeS004G016082E2LogK : Rat) * L2.lo))) = q11EdgeS004G016082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G016082E2LogValue : QI := ⟨((-661528945681 : Rat) / 1099511627776), ((-661528945679 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082E2LogValue_exact : logI q11EdgeS004G016082E2LogArgument = q11EdgeS004G016082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082E2LogArgument q11EdgeS004G016082E2LogK q11EdgeS004G016082E2LogPositive q11EdgeS004G016082E2LogValue q11EdgeS004G016082E2LogK_exact q11EdgeS004G016082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E2LogArgument = N3.frac (7960996404839107319766080503553) (14529938423335495482160407031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14529938423335495482160407031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14529938423335495482160407031249 rfl
  have hInt7 : (0 : Int) * 14529938423335495482160407031250 < (7960996404839107319766080503553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7960996404839107319766080503552 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082E2LogPositive.lo = N3.frac (-661528945681) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082E2LogPositive.hi = N3.frac (-661528945679) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082E2LogValue.lo = N3.frac (-661528945681) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082E2LogValue.hi = N3.frac (-661528945679) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-661528945681 : Int) * 1099511627776 = (-661528945681 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082E2LogPositive.lo = q11EdgeS004G016082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-661528945679 : Int) * 1099511627776 = (-661528945679 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082E2LogPositive.hi = q11EdgeS004G016082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082E2AtanMagnitude : Rat := ((599689705283941 : Rat) / 3944916357421875)
def q11EdgeS004G016082E2AtanReduced : Rat := ((599689705283941 : Rat) / 3944916357421875)
def q11EdgeS004G016082E2AtanRatio : Rat := ((-1546157536286111 : Rat) / 16379355134971441)
def q11EdgeS004G016082E2AtanDown : Rat := ((-51895150191 : Rat) / 549755813888)
def q11EdgeS004G016082E2AtanUp : Rat := ((-103790300381 : Rat) / 1099511627776)
def q11EdgeS004G016082E2AtanIndex : Nat := 1
theorem q11EdgeS004G016082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082E2AtanArgument = q11EdgeS004G016082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082E2AtanArgument = N3.frac (599689705283941) (3944916357421875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (0 : Int) * 3944916357421875 ≤ (599689705283941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599689705283941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082E2AtanMagnitude = N3.frac (599689705283941) (3944916357421875) := rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (599689705283941 : Int) * 3944916357421875 = (599689705283941 : Int) * 3944916357421875 := rfl
  have hBridge11 : q11EdgeS004G016082E2AtanArgument = q11EdgeS004G016082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082E2AtanMagnitude = q11EdgeS004G016082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G016082E2AtanMagnitude = N3.frac (599689705283941) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (599689705283941 : Int) * 1 ≤ (1 : Int) * 3944916357421875 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3345226652137934 rfl
  have hBridge6 : q11EdgeS004G016082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082E2AtanReduced = N3.frac (599689705283941) (3944916357421875) := rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (599689705283941 : Int) * 3944916357421875 = (599689705283941 : Int) * 3944916357421875 := rfl
  have hBridge11 : q11EdgeS004G016082E2AtanMagnitude = q11EdgeS004G016082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082E2AtanIndex_exact : atIdx q11EdgeS004G016082E2AtanReduced = q11EdgeS004G016082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G016082E2AtanReduced = N3.frac (599689705283941) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt12 : (1 : Int) * 3944916357421875 ≤ (599689705283941 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 852601284849653 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (599689705283941 : Int) * 8 < (3 : Int) * 3944916357421875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7037231429994096 rfl
  have hBridge25 : q11EdgeS004G016082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G016082E2AtanIndex]
theorem q11EdgeS004G016082E2AtanRatio_exact : (q11EdgeS004G016082E2AtanReduced - (q11EdgeS004G016082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082E2AtanReduced * ((q11EdgeS004G016082E2AtanIndex : Rat) / 4)) = q11EdgeS004G016082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G016082E2AtanReduced = N3.frac (599689705283941) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G016082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G016082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((599689705283941 : Int) * 4 - (1 : Int) * 3944916357421875) * (15779665429687500 : Int) = (-1546157536286111 : Int) * 3944916357421875 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082E2AtanReduced - ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1546157536286111) (15779665429687500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (599689705283941 : Int) * (1 : Int) * (15779665429687500 : Int) = (599689705283941 : Int) * 3944916357421875 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082E2AtanReduced * ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (599689705283941) (15779665429687500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15779665429687500 + (599689705283941 : Int) * 1) * (15779665429687500 : Int) = (16379355134971441 : Int) * 1 * 15779665429687500 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082E2AtanReduced * ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16379355134971441) (15779665429687500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16379355134971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16379355134971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1546157536286111 : Int) * 15779665429687500 * (16379355134971441 : Int) = (-1546157536286111 : Int) * 15779665429687500 * (16379355134971441 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082E2AtanReduced - ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082E2AtanReduced * ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1546157536286111) (16379355134971441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082E2AtanRatio = N3.frac (-1546157536286111) (16379355134971441) := rfl
  have hInt35 : (16379355134971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16379355134971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1546157536286111 : Int) * 16379355134971441 = (-1546157536286111 : Int) * 16379355134971441 := rfl
  have hBridge38 : ((q11EdgeS004G016082E2AtanReduced - ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082E2AtanReduced * ((q11EdgeS004G016082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082E2AtanDown_exact : rdn q11EdgeS004G016082E2AtanRatio = q11EdgeS004G016082E2AtanDown := by
  have hBridge1 : q11EdgeS004G016082E2AtanRatio = N3.frac (-1546157536286111) (16379355134971441) := rfl
  have hInt2 : 0 < (16379355134971441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103790300382 : Int) * 16379355134971441 ≤ (-1546157536286111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068323110771326 rfl
  have hInt4 : (-1546157536286111 : Int) * 1099511627776 < ((-103790300382 : Int)+1) * 16379355134971441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14311032024200114 rfl
  have hBridge5 : (rdn q11EdgeS004G016082E2AtanRatio) = N3.frac (-103790300382) 1099511627776 := root129_rdn_cert (-103790300382 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103790300382 : Int) * 549755813888 = (-51895150191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082E2AtanRatio) = q11EdgeS004G016082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082E2AtanUp_exact : rup q11EdgeS004G016082E2AtanRatio = q11EdgeS004G016082E2AtanUp := by
  have hBridge1 : q11EdgeS004G016082E2AtanRatio = N3.frac (-1546157536286111) (16379355134971441) := rfl
  have hInt2 : 0 < (16379355134971441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103790300381 : Int)-1) * 16379355134971441 < (-1546157536286111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068323110771325 rfl
  have hInt4 : (-1546157536286111 : Int) * 1099511627776 ≤ (-103790300381 : Int) * 16379355134971441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14311032024200115 rfl
  have hBridge5 : (rup q11EdgeS004G016082E2AtanRatio) = N3.frac (-103790300381) 1099511627776 := root129_rup_cert (-103790300381 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082E2AtanUp = N3.frac (-103790300381) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103790300381 : Int) * 1099511627776 = (-103790300381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082E2AtanRatio) = q11EdgeS004G016082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082E2AtanH0 : Rat := ((967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G016082E2AtanH1 : Rat := ((3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G016082E2AtanH2 : Rat := ((2112301031093759500497081323211883048233180453592323288952995888776743613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G016082E2AtanH3 : Rat := ((997869423449044868041005309778239297090156697031 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G016082E2AtanH4 : Rat := ((3300308044420112204413655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G016082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082E2AtanP1 : Rat := ((2693106613346447336481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G016082E2AtanP2 : Rat := ((7252823230850370994986460254660779233463361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G016082E2AtanP3 : Rat := ((19532626208435881030397057977152365585258844333915631283352172641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G016082E2AtanP4 : Rat := ((52603444817962813913835155770065093200297179802527062129698681978883814941578929416321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G016082E2AtanP5 : Rat := ((141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G016082E2AtanP6 : Rat := ((381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G016082E2AtanH6_exact : hsum (-q11EdgeS004G016082E2AtanDown ^ 2) 6 0 = q11EdgeS004G016082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge8 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (-2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082E2AtanH5_exact : hsum (-q11EdgeS004G016082E2AtanDown ^ 2) 5 1 = q11EdgeS004G016082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge8 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (-2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2693106613346447336481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH6)) = q11EdgeS004G016082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E2AtanDown ^ 2) 5 0 q11EdgeS004G016082E2AtanH6 q11EdgeS004G016082E2AtanH5 q11EdgeS004G016082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_31712e97c18445ad : q11EdgeS004G016082E2AtanH4 = N3.frac (3300308044420112204413655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanH4_exact : hsum (-q11EdgeS004G016082E2AtanDown ^ 2) 4 2 = q11EdgeS004G016082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge8 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (-2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E2AtanH4 = N3.frac (3300308044420112204413655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31712e97c18445ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2693106613346447336481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2693106613346447336481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH5) = N3.frac (-2693106613346447336481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2693106613346447336481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300308044420112204413655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH5)) = N3.frac (3300308044420112204413655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300308044420112204413655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300308044420112204413655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH5)) = q11EdgeS004G016082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E2AtanDown ^ 2) 4 1 q11EdgeS004G016082E2AtanH5 q11EdgeS004G016082E2AtanH4 q11EdgeS004G016082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_098343fd460c8dc5 : q11EdgeS004G016082E2AtanH3 = N3.frac (997869423449044868041005309778239297090156697031) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanH3_exact : hsum (-q11EdgeS004G016082E2AtanDown ^ 2) 3 3 = q11EdgeS004G016082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge8 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (-2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E2AtanH3 = N3.frac (997869423449044868041005309778239297090156697031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_098343fd460c8dc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E2AtanH4 = N3.frac (3300308044420112204413655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31712e97c18445ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2693106613346447336481 : Int) * (3300308044420112204413655 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-987564602278698317718287530600754131899560895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH4) = N3.frac (-987564602278698317718287530600754131899560895) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-987564602278698317718287530600754131899560895 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997869423449044868041005309778239297090156697031 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH4)) = N3.frac (997869423449044868041005309778239297090156697031) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997869423449044868041005309778239297090156697031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997869423449044868041005309778239297090156697031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH4)) = q11EdgeS004G016082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E2AtanDown ^ 2) 3 2 q11EdgeS004G016082E2AtanH4 q11EdgeS004G016082E2AtanH3 q11EdgeS004G016082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f9f9489e72f3467 : q11EdgeS004G016082E2AtanH2 = N3.frac (2112301031093759500497081323211883048233180453592323288952995888776743613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanH2_exact : hsum (-q11EdgeS004G016082E2AtanDown ^ 2) 2 4 = q11EdgeS004G016082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge8 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (-2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E2AtanH2 = N3.frac (2112301031093759500497081323211883048233180453592323288952995888776743613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9f9f9489e72f3467
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E2AtanH3 = N3.frac (997869423449044868041005309778239297090156697031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_098343fd460c8dc5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2693106613346447336481 : Int) * (997869423449044868041005309778239297090156697031 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2687368743546829206564696473888158224352221967231154007412314430687911 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH3) = N3.frac (-2687368743546829206564696473888158224352221967231154007412314430687911) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2687368743546829206564696473888158224352221967231154007412314430687911 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2112301031093759500497081323211883048233180453592323288952995888776743613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH3)) = N3.frac (2112301031093759500497081323211883048233180453592323288952995888776743613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2112301031093759500497081323211883048233180453592323288952995888776743613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2112301031093759500497081323211883048233180453592323288952995888776743613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH3)) = q11EdgeS004G016082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E2AtanDown ^ 2) 2 3 q11EdgeS004G016082E2AtanH3 q11EdgeS004G016082E2AtanH2 q11EdgeS004G016082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_88067a67209f9743 : q11EdgeS004G016082E2AtanH1 = N3.frac (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanH1_exact : hsum (-q11EdgeS004G016082E2AtanDown ^ 2) 1 5 = q11EdgeS004G016082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge8 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (-2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E2AtanH1 = N3.frac (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_88067a67209f9743
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E2AtanH2 = N3.frac (2112301031093759500497081323211883048233180453592323288952995888776743613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9f9f9489e72f3467
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2693106613346447336481 : Int) * (2112301031093759500497081323211883048233180453592323288952995888776743613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5688651876217123399888769439868715457320584207660686076667714905912891861647858914980478645853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH2) = N3.frac (-5688651876217123399888769439868715457320584207660686076667714905912891861647858914980478645853) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5688651876217123399888769439868715457320584207660686076667714905912891861647858914980478645853 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH2)) = N3.frac (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH2)) = q11EdgeS004G016082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E2AtanDown ^ 2) 1 4 q11EdgeS004G016082E2AtanH2 q11EdgeS004G016082E2AtanH1 q11EdgeS004G016082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35757e2bfb34d404 : q11EdgeS004G016082E2AtanH0 = N3.frac (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanH0_exact : hsum (-q11EdgeS004G016082E2AtanDown ^ 2) 0 6 = q11EdgeS004G016082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge8 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (-2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E2AtanH0 = N3.frac (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35757e2bfb34d404
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E2AtanH1 = N3.frac (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_88067a67209f9743
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2693106613346447336481 : Int) * (3195258297611779808402221804474446838479761845452452771573164898296146458889847875438028890119401 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2868390417549465011761437341171244006236514389290076415591360075326931250694295049244941212094130320952469364837722627 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH1) = N3.frac (-2868390417549465011761437341171244006236514389290076415591360075326931250694295049244941212094130320952469364837722627) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2868390417549465011761437341171244006236514389290076415591360075326931250694295049244941212094130320952469364837722627 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH1)) = N3.frac (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082E2AtanDown ^ 2)) * q11EdgeS004G016082E2AtanH1)) = q11EdgeS004G016082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E2AtanDown ^ 2) 0 5 q11EdgeS004G016082E2AtanH1 q11EdgeS004G016082E2AtanH0 q11EdgeS004G016082E2AtanH1_exact hBridge33
theorem q11EdgeS004G016082E2AtanP0_exact : (q11EdgeS004G016082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_73e33f76a4791002 : q11EdgeS004G016082E2AtanP1 = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanP1_exact : (q11EdgeS004G016082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G016082E2AtanP1 = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73e33f76a4791002
  have hBridge2 : q11EdgeS004G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge10 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2693106613346447336481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E2AtanP0 * (q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2693106613346447336481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2693106613346447336481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E2AtanP0 * (q11EdgeS004G016082E2AtanDown ^ 2)) = q11EdgeS004G016082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2AtanDown ^ 2) 0 q11EdgeS004G016082E2AtanP0 q11EdgeS004G016082E2AtanP1 q11EdgeS004G016082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30c58b7a5ce39c30 : q11EdgeS004G016082E2AtanP2 = N3.frac (7252823230850370994986460254660779233463361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanP2_exact : (q11EdgeS004G016082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G016082E2AtanP2 = N3.frac (7252823230850370994986460254660779233463361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_30c58b7a5ce39c30
  have hBridge2 : q11EdgeS004G016082E2AtanP1 = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73e33f76a4791002
  have hBridge3 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge10 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2693106613346447336481 : Int) * (2693106613346447336481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7252823230850370994986460254660779233463361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E2AtanP1 * (q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (7252823230850370994986460254660779233463361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7252823230850370994986460254660779233463361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7252823230850370994986460254660779233463361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E2AtanP1 * (q11EdgeS004G016082E2AtanDown ^ 2)) = q11EdgeS004G016082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2AtanDown ^ 2) 1 q11EdgeS004G016082E2AtanP1 q11EdgeS004G016082E2AtanP2 q11EdgeS004G016082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_41ebdc7e469d254e : q11EdgeS004G016082E2AtanP3 = N3.frac (19532626208435881030397057977152365585258844333915631283352172641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanP3_exact : (q11EdgeS004G016082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G016082E2AtanP3 = N3.frac (19532626208435881030397057977152365585258844333915631283352172641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41ebdc7e469d254e
  have hBridge2 : q11EdgeS004G016082E2AtanP2 = N3.frac (7252823230850370994986460254660779233463361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_30c58b7a5ce39c30
  have hBridge3 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge10 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7252823230850370994986460254660779233463361 : Int) * (2693106613346447336481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19532626208435881030397057977152365585258844333915631283352172641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E2AtanP2 * (q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (19532626208435881030397057977152365585258844333915631283352172641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19532626208435881030397057977152365585258844333915631283352172641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19532626208435881030397057977152365585258844333915631283352172641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E2AtanP2 * (q11EdgeS004G016082E2AtanDown ^ 2)) = q11EdgeS004G016082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2AtanDown ^ 2) 2 q11EdgeS004G016082E2AtanP2 q11EdgeS004G016082E2AtanP3 q11EdgeS004G016082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd04b6f10d43e9d4 : q11EdgeS004G016082E2AtanP4 = N3.frac (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanP4_exact : (q11EdgeS004G016082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G016082E2AtanP4 = N3.frac (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd04b6f10d43e9d4
  have hBridge2 : q11EdgeS004G016082E2AtanP3 = N3.frac (19532626208435881030397057977152365585258844333915631283352172641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41ebdc7e469d254e
  have hBridge3 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge10 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19532626208435881030397057977152365585258844333915631283352172641 : Int) * (2693106613346447336481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E2AtanP3 * (q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E2AtanP3 * (q11EdgeS004G016082E2AtanDown ^ 2)) = q11EdgeS004G016082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2AtanDown ^ 2) 3 q11EdgeS004G016082E2AtanP3 q11EdgeS004G016082E2AtanP4 q11EdgeS004G016082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5180d5f8e8f01716 : q11EdgeS004G016082E2AtanP5 = N3.frac (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanP5_exact : (q11EdgeS004G016082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G016082E2AtanP5 = N3.frac (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5180d5f8e8f01716
  have hBridge2 : q11EdgeS004G016082E2AtanP4 = N3.frac (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd04b6f10d43e9d4
  have hBridge3 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge10 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52603444817962813913835155770065093200297179802527062129698681978883814941578929416321 : Int) * (2693106613346447336481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E2AtanP4 * (q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E2AtanP4 * (q11EdgeS004G016082E2AtanDown ^ 2)) = q11EdgeS004G016082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2AtanDown ^ 2) 4 q11EdgeS004G016082E2AtanP4 q11EdgeS004G016082E2AtanP5 q11EdgeS004G016082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_abc86906b7a8ebc8 : q11EdgeS004G016082E2AtanP6 = N3.frac (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanP6_exact : (q11EdgeS004G016082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G016082E2AtanP6 = N3.frac (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_abc86906b7a8ebc8
  have hBridge2 : q11EdgeS004G016082E2AtanP5 = N3.frac (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5180d5f8e8f01716
  have hBridge3 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51895150191 : Int) * (-51895150191 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2693106613346447336481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E2AtanDown ^ 2) = (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanDown) := pow_two q11EdgeS004G016082E2AtanDown
  have hBridge10 : (q11EdgeS004G016082E2AtanDown ^ 2) = N3.frac (2693106613346447336481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141666685124060558686346348981199446690420458502671647313194834362472040116514995444424445947688910420106401 : Int) * (2693106613346447336481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E2AtanP5 * (q11EdgeS004G016082E2AtanDown ^ 2)) = N3.frac (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E2AtanP5 * (q11EdgeS004G016082E2AtanDown ^ 2)) = q11EdgeS004G016082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E2AtanDown ^ 2) 5 q11EdgeS004G016082E2AtanP5 q11EdgeS004G016082E2AtanP6 q11EdgeS004G016082E2AtanP5_exact hBridge19
def q11EdgeS004G016082E2AtanSeries : QI := ⟨((-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311 : Rat) / (5005 * 2 ^ 507)), ((-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G016082E2AtanShifted : QI := ⟨((30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Rat) / (477313995361328125 * 2 ^ 507)), ((30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G016082E2AtanPositive : QI := ⟨((30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Rat) / (477313995361328125 * 2 ^ 507)), ((30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G016082E2AtanValue : QI := ⟨((165873233357 : Rat) / 1099511627776), ((165873233359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b5523b3fd47402e7 : q11EdgeS004G016082E2AtanSeries.lo = N3.frac (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa1334c87a3288f2 : q11EdgeS004G016082E2AtanSeries.hi = N3.frac (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanSeries_exact : atser q11EdgeS004G016082E2AtanRatio = q11EdgeS004G016082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082E2AtanRatio q11EdgeS004G016082E2AtanDown q11EdgeS004G016082E2AtanUp q11EdgeS004G016082E2AtanH0 q11EdgeS004G016082E2AtanP6 q11EdgeS004G016082E2AtanSeries
    q11EdgeS004G016082E2AtanDown_exact q11EdgeS004G016082E2AtanUp_exact q11EdgeS004G016082E2AtanH0_exact q11EdgeS004G016082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E2AtanDown = N3.frac (-51895150191) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082E2AtanUp = N3.frac (-103790300381) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082E2AtanH0 = N3.frac (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35757e2bfb34d404
  have hBridge7 : q11EdgeS004G016082E2AtanP6 = N3.frac (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_abc86906b7a8ebc8
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-51895150191 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51895150190 rfl
  have hBridge11 : q11EdgeS004G016082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-51895150191 : Int) * (967997042261610502778794110726367400150928261234978529482654589405287653198996974416002579308270191068522844316322223613 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-50234351892610051355248543226011120334678618184855693930162681446562840132319869597873038367046070453909259778310052507147721660083 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanH0) = N3.frac (-50234351892610051355248543226011120334678618184855693930162681446562840132319869597873038367046070453909259778310052507147721660083) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082E2AtanDown) = N3.frac (51895150191) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-51895150191) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (51895150191 : Int) * (381523486598476261739997230853903523459907756794564209973010072213186060636874236746245150432398754879774133569356682375068914881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19799218638421901314745383287087422528576005005859810408942617753859046387378221628724883236994721976887272809738659947103683931724889892271 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082E2AtanDown) * q11EdgeS004G016082E2AtanP6) = N3.frac (19799218638421901314745383287087422528576005005859810408942617753859046387378221628724883236994721976887272809738659947103683931724889892271) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19799218638421901314745383287087422528576005005859810408942617753859046387378221628724883236994721976887272809738659947103683931724889892271 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19799218638421901314745383287087422528576005005859810408942617753859046387378221628724883236994721976887272809738659947103683931724889892271 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082E2AtanDown) * q11EdgeS004G016082E2AtanP6) / (13 : Rat)) = N3.frac (19799218638421901314745383287087422528576005005859810408942617753859046387378221628724883236994721976887272809738659947103683931724889892271) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-50234351892610051355248543226011120334678618184855693930162681446562840132319869597873038367046070453909259778310052507147721660083 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19799218638421901314745383287087422528576005005859810408942617753859046387378221628724883236994721976887272809738659947103683931724889892271 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanH0) - (((-q11EdgeS004G016082E2AtanDown) * q11EdgeS004G016082E2AtanP6) / (13 : Rat))) = N3.frac (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-50234351892610051355248543226011120334678618184855693930162681446562840132319869597873038367046070453909259778310052507147721660083 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19799218638421901314745383287087422528576005005859810408942617753859046387378221628724883236994721976887272809738659947103683931724889892271 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-197371216362388117341598174353938421246027547531491821160026339124418747953286048352978676104877604631236740322852256641562436987206293248781921712927986641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanH0) + (((-q11EdgeS004G016082E2AtanDown) * q11EdgeS004G016082E2AtanP6) / (13 : Rat))) = N3.frac (-197371216362388117341598174353938421246027547531491821160026339124418747953286048352978676104877604631236740322852256641562436987206293248781921712927986641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-103790300381 : Int) * 549755813888 - (-51895150191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G016082E2AtanUp - q11EdgeS004G016082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-197371216362388117341598174353938421246027547531491821160026339124418747953286048352978676104877604631236740322852256641562436987206293248781921712927986641 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanH0) + (((-q11EdgeS004G016082E2AtanDown) * q11EdgeS004G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G016082E2AtanUp - q11EdgeS004G016082E2AtanDown)) = N3.frac (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082E2AtanSeries.lo = N3.frac (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5523b3fd47402e7
  have hBridge53 : q11EdgeS004G016082E2AtanSeries.hi = N3.frac (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa1334c87a3288f2
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanH0) - (((-q11EdgeS004G016082E2AtanDown) * q11EdgeS004G016082E2AtanP6) / (13 : Rat))) = q11EdgeS004G016082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082E2AtanDown * q11EdgeS004G016082E2AtanH0) + (((-q11EdgeS004G016082E2AtanDown) * q11EdgeS004G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G016082E2AtanUp - q11EdgeS004G016082E2AtanDown)) = q11EdgeS004G016082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f6a880e88661dc92 : q11EdgeS004G016082E2AtanShifted.lo = N3.frac (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1121378f58e16e7 : q11EdgeS004G016082E2AtanShifted.hi = N3.frac (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanShifted_exact : atanS q11EdgeS004G016082E2AtanReduced = q11EdgeS004G016082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082E2AtanReduced q11EdgeS004G016082E2AtanRatio q11EdgeS004G016082E2AtanIndex q11EdgeS004G016082E2AtanSeries q11EdgeS004G016082E2AtanShifted
    q11EdgeS004G016082E2AtanIndex_exact q11EdgeS004G016082E2AtanRatio_exact q11EdgeS004G016082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082E2AtanSeries.lo = N3.frac (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5523b3fd47402e7
  have hBridge9 : q11EdgeS004G016082E2AtanSeries.hi = N3.frac (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa1334c87a3288f2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-197371216362403362739949759217950775191158604846838824683880851178433633768956519818696957335531722791329226258774459841625935755365563085409349878145035311 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G016082E2AtanSeries.lo) = N3.frac (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-197371216360480847872075281151049640223674666994349275541857615905418493975878213202491258266901270152985668873187347731618267047314726217742512793499522001 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G016082E2AtanSeries.hi) = N3.frac (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082E2AtanShifted.lo = N3.frac (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6a880e88661dc92
  have hBridge21 : q11EdgeS004G016082E2AtanShifted.hi = N3.frac (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1121378f58e16e7
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G016082E2AtanSeries.lo) = q11EdgeS004G016082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G016082E2AtanSeries.hi) = q11EdgeS004G016082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_46a5bcd6274e8954 : q11EdgeS004G016082E2AtanPositive.lo = N3.frac (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1496b8da02ce830 : q11EdgeS004G016082E2AtanPositive.hi = N3.frac (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E2AtanPositive_exact : atanP q11EdgeS004G016082E2AtanMagnitude = q11EdgeS004G016082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082E2AtanMagnitude q11EdgeS004G016082E2AtanReduced q11EdgeS004G016082E2AtanShifted q11EdgeS004G016082E2AtanPositive
    q11EdgeS004G016082E2AtanReduced_exact q11EdgeS004G016082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E2AtanMagnitude = N3.frac (599689705283941) (3944916357421875) := rfl
  have hInt5 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (599689705283941 : Int) * 1 ≤ (1 : Int) * 3944916357421875 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3345226652137934 rfl
  have hBridge8 : q11EdgeS004G016082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082E2AtanShifted.lo = N3.frac (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6a880e88661dc92
  have hBridge10 : q11EdgeS004G016082E2AtanShifted.hi = N3.frac (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1121378f58e16e7
  have hBridge11 : q11EdgeS004G016082E2AtanPositive.lo = N3.frac (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46a5bcd6274e8954
  have hBridge12 : q11EdgeS004G016082E2AtanPositive.hi = N3.frac (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1496b8da02ce830
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G016082E2AtanShifted.lo = q11EdgeS004G016082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G016082E2AtanShifted.hi = q11EdgeS004G016082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G016082E2AtanValue_exact : atanI q11EdgeS004G016082E2AtanArgument = q11EdgeS004G016082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082E2AtanArgument q11EdgeS004G016082E2AtanMagnitude q11EdgeS004G016082E2AtanPositive q11EdgeS004G016082E2AtanValue
    q11EdgeS004G016082E2AtanMagnitude_exact q11EdgeS004G016082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E2AtanArgument = N3.frac (599689705283941) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (0 : Int) * 3944916357421875 ≤ (599689705283941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599689705283941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082E2AtanPositive.lo = N3.frac (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46a5bcd6274e8954
  have hBridge10 : q11EdgeS004G016082E2AtanPositive.hi = N3.frac (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1496b8da02ce830
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (165873233357 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124635261452230620421488241020095094769453850358302212382570856015262878481678021701957432899107610219777152074362456791520652488331291180304468725805143756999717036228608 rfl
  have hInt13 : (30170913104442699258252680189486432813035973986840698491174168842036266186629273275903416162209044158508647977479727630575739104030319744590502678933580333638977339212033 : Int) * 1099511627776 < ((165873233357 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75356437675213105889742403909374311442024341053386499426070175446176936594071442985429857287551939420606000440999337097653326625586633529557705109458856243000282963771391 rfl
  have hBridge14 : (rdn q11EdgeS004G016082E2AtanPositive.lo) = N3.frac (165873233357) 1099511627776 := root129_rdn_cert (165873233357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((165873233359 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126233857774208162756757426837669943111534182132378198606022864667957814294641906174582130606001124313668590955406296116641934998765685796581518414405886305441712057614335 rfl
  have hInt17 : (30170913104626044563892768078679615150100186551999620246371252734264316213193628952584926456101698010210803442556407488638669859520603427933391222168655840460740261101311 : Int) * 1099511627776 ≤ (165873233359 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73757841353235563554473218091799463099944009279310513202618166793482000781107558512805159580658425326714561559955497772532044115152238913280655420858113694558287942385664 rfl
  have hBridge18 : (rup q11EdgeS004G016082E2AtanPositive.hi) = N3.frac (165873233359) 1099511627776 := root129_rup_cert (165873233359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082E2AtanValue.lo = N3.frac (165873233357) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082E2AtanValue.hi = N3.frac (165873233359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (165873233357 : Int) * 1099511627776 = (165873233357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082E2AtanPositive.lo) = q11EdgeS004G016082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (165873233359 : Int) * 1099511627776 = (165873233359 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082E2AtanPositive.hi) = q11EdgeS004G016082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082E2 : EV := ⟨⟨((-18862579599 : Rat) / 549755813888), ((-37725159195 : Rat) / 1099511627776)⟩, ⟨((-661528945681 : Rat) / 2199023255552), ((-661528945679 : Rat) / 2199023255552)⟩, ⟨((165873233357 : Rat) / 1099511627776), ((165873233359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082E2AtU_exact : edge q11EdgeS004G016082E2U q11EdgeS004G016082Y = q11EdgeS004G016082E2 := by
  refine q11Edge082_exact q11EdgeS004G016082E2U q11EdgeS004G016082Y q11EdgeS004G016082E2LogArgument q11EdgeS004G016082E2AtanArgument q11EdgeS004G016082E2LogValue q11EdgeS004G016082E2AtanValue q11EdgeS004G016082E2
    q11EdgeS004G016082E2LogArgument_exact q11EdgeS004G016082E2AtanArgument_exact q11EdgeS004G016082E2LogValue_exact q11EdgeS004G016082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E2U = N3.frac (599689705283941) (5390721366076250) := rfl
  have hBridge5 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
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
  have hInt17 : 0 < (5390721366076250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5390721366076249 rfl
  have hInt18 : (0 : Int) * 5390721366076250 ≤ (599689705283941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599689705283941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082E2LogValue.lo = N3.frac (-661528945681) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082E2LogValue.hi = N3.frac (-661528945679) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-661528945681 : Int) * (2199023255552 : Int) = (-661528945681 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.lo) = N3.frac (-661528945681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-661528945679 : Int) * (2199023255552 : Int) = (-661528945679 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.hi) = N3.frac (-661528945679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082E2AtanValue.lo = N3.frac (165873233357) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082E2AtanValue.hi = N3.frac (165873233359) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-661528945681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2860552201233 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2860552201233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (599689705283941 : Int) * (-2860552201233 : Int) * (11854321648202720047267840000 : Int) = (-1715443706506746458835299253 : Int) * 5390721366076250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1715443706506746458835299253) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (165873233357 : Int) * (9483457318562176037814272 : Int) = (1046969650445576145234375 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.lo) = N3.frac (1046969650445576145234375) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1715443706506746458835299253 : Int) * 9483457318562176037814272 + (1046969650445576145234375 : Int) * 11854321648202720047267840000) * (11854321648202720047267840000 : Int) = (-406731643449776277292330503 : Int) * 11854321648202720047267840000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.lo)) = N3.frac (-406731643449776277292330503) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-661528945679 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2860552201231 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2860552201231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (599689705283941 : Int) * (-2860552201231 : Int) * (11854321648202720047267840000 : Int) = (-1715443706505547079424731371 : Int) * 5390721366076250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1715443706505547079424731371) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (165873233359 : Int) * (9483457318562176037814272 : Int) = (1046969650458199877578125 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.hi) = N3.frac (1046969650458199877578125) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1715443706505547079424731371 : Int) * 9483457318562176037814272 + (1046969650458199877578125 : Int) * 11854321648202720047267840000) * (11854321648202720047267840000 : Int) = (-406731643432797232452075121 : Int) * 11854321648202720047267840000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.hi)) = N3.frac (-406731643432797232452075121) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11854321648202720047267840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-37725159198 : Int) * 11854321648202720047267840000 ≤ (-406731643449776277292330503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5274201611085491791485468672 rfl
  have hInt80 : (-406731643449776277292330503 : Int) * 1099511627776 < ((-37725159198 : Int)+1) * 11854321648202720047267840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6580120037117228255782371327 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.lo))) = N3.frac (-37725159198) 1099511627776 := root129_rdn_cert (-37725159198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11854321648202720047267840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-37725159195 : Int)-1) * 11854321648202720047267840000 < (-406731643432797232452075121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234215545070940651314479103 rfl
  have hInt84 : (-406731643432797232452075121 : Int) * 1099511627776 ≤ (-37725159195 : Int) * 11854321648202720047267840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11620106103131779395953360896 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.hi))) = N3.frac (-37725159195) 1099511627776 := root129_rup_cert (-37725159195 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082E2.g.lo = N3.frac (-18862579599) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-37725159198 : Int) * 549755813888 = (-18862579599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.lo))) = q11EdgeS004G016082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082E2.g.hi = N3.frac (-37725159195) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-37725159195 : Int) * 1099511627776 = (-37725159195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E2AtanValue.hi))) = q11EdgeS004G016082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082E2.l.lo = N3.frac (-661528945681) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-661528945681 : Int) * 2199023255552 = (-661528945681 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.lo) = q11EdgeS004G016082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082E2.l.hi = N3.frac (-661528945679) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-661528945679 : Int) * 2199023255552 = (-661528945679 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E2LogValue.hi) = q11EdgeS004G016082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082E2.a.lo = N3.frac (165873233357) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (165873233357 : Int) * 1099511627776 = (165873233357 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082E2AtanValue.lo = q11EdgeS004G016082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082E2.a.hi = N3.frac (165873233359) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (165873233359 : Int) * 1099511627776 = (165873233359 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082E2AtanValue.hi = q11EdgeS004G016082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082E2_exact : edge (q11EdgeS004G016082X - 2) q11EdgeS004G016082Y = q11EdgeS004G016082E2 := by
  rw [q11EdgeS004G016082E2U_exact]
  exact q11EdgeS004G016082E2AtU_exact

end Li2Lean.P0.Q11Data
end
