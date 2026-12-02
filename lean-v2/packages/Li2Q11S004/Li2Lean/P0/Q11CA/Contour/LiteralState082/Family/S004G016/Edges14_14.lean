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
def q11EdgeS004G016082E0U : Rat := ((11381132437436441 : Rat) / 5390721366076250)
def q11EdgeS004G016082E0LogArgument : Rat := ((72546270312761309619230321631053 : Rat) / 14529938423335495482160407031250)
def q11EdgeS004G016082E0AtanArgument : Rat := ((11381132437436441 : Rat) / 3944916357421875)
theorem q11EdgeS004G016082E0U_exact : q11EdgeS004G016082X = q11EdgeS004G016082E0U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : q11EdgeS004G016082E0U = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11381132437436441 : Int) * 5390721366076250 = (11381132437436441 : Int) * 5390721366076250 := rfl
  have hBridge6 : q11EdgeS004G016082X = q11EdgeS004G016082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G016082E0LogArgument_exact : q11EdgeS004G016082E0U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082E0LogArgument := by
  have hBridge1 : q11EdgeS004G016082E0U = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hInt2 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11381132437436441 : Int) * (11381132437436441 : Int) * (29059876846670990964320814062500 : Int) = (129530175558467944613063914746481 : Int) * 5390721366076250 * 5390721366076250 := rfl
  have hBridge6 : (q11EdgeS004G016082E0U * q11EdgeS004G016082E0U) = N3.frac (129530175558467944613063914746481) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0U ^ 2) = (q11EdgeS004G016082E0U * q11EdgeS004G016082E0U) := pow_two q11EdgeS004G016082E0U
  have hBridge8 : (q11EdgeS004G016082E0U ^ 2) = N3.frac (129530175558467944613063914746481) (29059876846670990964320814062500) := hBridge7.trans hBridge6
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
  have hInt20 : ((129530175558467944613063914746481 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 29059876846670990964320814062500) * (14529938423335495482160407031250 : Int) = (72546270312761309619230321631053 : Int) * 29059876846670990964320814062500 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082E0U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (72546270312761309619230321631053) (14529938423335495482160407031250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082E0LogArgument = N3.frac (72546270312761309619230321631053) (14529938423335495482160407031250) := rfl
  have hInt23 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72546270312761309619230321631053 : Int) * 14529938423335495482160407031250 = (72546270312761309619230321631053 : Int) * 14529938423335495482160407031250 := rfl
  have hBridge26 : ((q11EdgeS004G016082E0U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082E0AtanArgument_exact : q11EdgeS004G016082E0U / q11EdgeS004G016082Y = q11EdgeS004G016082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G016082E0U = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11381132437436441 : Int) * 8625154185722 * (3944916357421875 : Int) = (11381132437436441 : Int) * 5390721366076250 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082E0U / q11EdgeS004G016082Y) = N3.frac (11381132437436441) (3944916357421875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082E0AtanArgument = N3.frac (11381132437436441) (3944916357421875) := rfl
  have hInt10 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11381132437436441 : Int) * 3944916357421875 = (11381132437436441 : Int) * 3944916357421875 := rfl
  have hBridge13 : (q11EdgeS004G016082E0U / q11EdgeS004G016082Y) = q11EdgeS004G016082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082E0LogK : Int := 2
def q11EdgeS004G016082E0LogDown : Rat := ((1372432997247 : Rat) / 1099511627776)
def q11EdgeS004G016082E0LogUp : Rat := ((10722132791 : Rat) / 8589934592)
def q11EdgeS004G016082E0LogY : Rat := ((272921369471 : Rat) / 2471944625023)
theorem q11EdgeS004G016082E0LogK_exact : logRed q11EdgeS004G016082E0LogArgument = q11EdgeS004G016082E0LogK := by
  have hBridge1 : q11EdgeS004G016082E0LogArgument = N3.frac (72546270312761309619230321631053) (14529938423335495482160407031250) := rfl
  have hInt2 : (14529938423335495482160407031250 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-532116354141351807080295779283 : Int) * 72546270312761309619230321631053 + (2656794250647471700188389835356 : Int) * 14529938423335495482160407031250 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082E0LogArgument.num = (72546270312761309619230321631053 : Int) ∧ q11EdgeS004G016082E0LogArgument.den = (14529938423335495482160407031250 : Nat) := N3.canonical hInt2 (-532116354141351807080295779283) (2656794250647471700188389835356) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 105 ≤ 72546270312761309619230321631053 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (72546270312761309619230321631053 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 72546270312761309619230321631053 = 105 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 103 ≤ 14529938423335495482160407031250 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (14529938423335495482160407031250 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 14529938423335495482160407031250 = 103 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58119753693341981928641628125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72546270312761309619230321631053 : Int) * 1 * (58119753693341981928641628125000 : Int) = (72546270312761309619230321631053 : Int) * 14529938423335495482160407031250 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082E0LogArgument / pow2z (2 : Int)) = N3.frac (72546270312761309619230321631053) (58119753693341981928641628125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (58119753693341981928641628125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58119753693341981928641628124999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (72546270312761309619230321631053 : Int) * 3 ≤ (4 : Int) * 58119753693341981928641628125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14840203835083998856875547606841 rfl
  have hBridge42 : (q11EdgeS004G016082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (58119753693341981928641628125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58119753693341981928641628124999 rfl
  have hInt45 : (2 : Int) * 58119753693341981928641628125000 ≤ (72546270312761309619230321631053 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101399303551599965000407708643159 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (105 : Int) - 103 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G016082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 72546270312761309619230321631053 : Int) - (Nat.log2 14529938423335495482160407031250 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G016082E0LogDown_exact : rdn (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK) = q11EdgeS004G016082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G016082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogArgument = N3.frac (72546270312761309619230321631053) (14529938423335495482160407031250) := rfl
  have hInt10 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58119753693341981928641628125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72546270312761309619230321631053 : Int) * 1 * (58119753693341981928641628125000 : Int) = (72546270312761309619230321631053 : Int) * 14529938423335495482160407031250 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK) = N3.frac (72546270312761309619230321631053) (58119753693341981928641628125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58119753693341981928641628125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1372432997247 : Int) * 58119753693341981928641628125000 ≤ (72546270312761309619230321631053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51157798292518325887384567053128 rfl
  have hInt18 : (72546270312761309619230321631053 : Int) * 1099511627776 < ((1372432997247 : Int)+1) * 58119753693341981928641628125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6961955400823656041257061071871 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK)) = N3.frac (1372432997247) 1099511627776 := root129_rdn_cert (1372432997247 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082E0LogDown = N3.frac (1372432997247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1372432997247 : Int) * 1099511627776 = (1372432997247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK)) = q11EdgeS004G016082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082E0LogUp_exact : rup (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK) = q11EdgeS004G016082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G016082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogArgument = N3.frac (72546270312761309619230321631053) (14529938423335495482160407031250) := rfl
  have hInt10 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58119753693341981928641628125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72546270312761309619230321631053 : Int) * 1 * (58119753693341981928641628125000 : Int) = (72546270312761309619230321631053 : Int) * 14529938423335495482160407031250 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK) = N3.frac (72546270312761309619230321631053) (58119753693341981928641628125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58119753693341981928641628125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1372432997248 : Int)-1) * 58119753693341981928641628125000 < (72546270312761309619230321631053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51157798292518325887384567053127 rfl
  have hInt18 : (72546270312761309619230321631053 : Int) * 1099511627776 ≤ (1372432997248 : Int) * 58119753693341981928641628125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6961955400823656041257061071872 rfl
  have hBridge19 : (rup (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK)) = N3.frac (1372432997248) 1099511627776 := root129_rup_cert (1372432997248 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082E0LogUp = N3.frac (10722132791) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1372432997248 : Int) * 8589934592 = (10722132791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082E0LogArgument / pow2z q11EdgeS004G016082E0LogK)) = q11EdgeS004G016082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082E0LogY_exact : logCoordinate q11EdgeS004G016082E0LogDown = q11EdgeS004G016082E0LogY := by
  have hBridge1 : q11EdgeS004G016082E0LogDown = N3.frac (1372432997247) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1372432997247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (272921369471 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082E0LogDown - (1 : Rat)) = N3.frac (272921369471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1372432997247 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2471944625023 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082E0LogDown + (1 : Rat)) = N3.frac (2471944625023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (272921369471 : Int) * 1099511627776 * (2471944625023 : Int) = (272921369471 : Int) * 1099511627776 * (2471944625023 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082E0LogDown - (1 : Rat)) / (q11EdgeS004G016082E0LogDown + (1 : Rat))) = N3.frac (272921369471) (2471944625023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082E0LogDown = ((q11EdgeS004G016082E0LogDown - (1 : Rat)) / (q11EdgeS004G016082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082E0LogDown = N3.frac (272921369471) (2471944625023) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt23 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272921369471 : Int) * 2471944625023 = (272921369471 : Int) * 2471944625023 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082E0LogDown = q11EdgeS004G016082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082E0LogH0 : Rat := ((29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252 : Rat) / 29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785)
def q11EdgeS004G016082E0LogH1 : Rat := ((1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387 : Rat) / 4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665)
def q11EdgeS004G016082E0LogH2 : Rat := ((159502171317114791681365472071686576150897816174263793001296764895156838541152 : Rat) / 790561508648979110490840641980885908141445170306713127388457532025344855605385)
def q11EdgeS004G016082E0LogH3 : Rat := ((3731891115445450562753014916208600655072229403250415 : Rat) / 25875466335813844948766365806158323813524718527429813)
def q11EdgeS004G016082E0LogH4 : Rat := ((67885987186206435672634388 : Rat) / 604940512688829907697302371)
def q11EdgeS004G016082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082E0LogP1 : Rat := ((74486073913926090819841 : Rat) / 6110510229180100077750529)
def q11EdgeS004G016082E0LogP2 : Rat := ((5548175207110860870083512630022259775519265281 : Rat) / 37338335260914639175709041567328028590944759779841)
def q11EdgeS004G016082E0LogP3 : Rat := ((413261788564271780080274819358657991276289174341610827558571257240321 : Rat) / 228156279552374923662580271855955529045150121300638709203018046760561285889)
def q11EdgeS004G016082E0LogP4 : Rat := ((30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961 : Rat) / 1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281)
def q11EdgeS004G016082E0LogP5 : Rat := ((2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201 : Rat) / 8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649)
def q11EdgeS004G016082E0LogP6 : Rat := ((170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041 : Rat) / 52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321)
theorem q11EdgeS004G016082E0LogH6_exact : hsum (q11EdgeS004G016082E0LogY ^ 2) 6 0 = q11EdgeS004G016082E0LogH6 := by
  have hBridge1 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt2 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge6 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge8 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082E0LogH5_exact : hsum (q11EdgeS004G016082E0LogY ^ 2) 5 1 = q11EdgeS004G016082E0LogH5 := by
  have hBridge1 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt2 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge6 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge8 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74486073913926090819841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6110510229180100077750529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH6)) = q11EdgeS004G016082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 5 0 q11EdgeS004G016082E0LogH6 q11EdgeS004G016082E0LogH5 q11EdgeS004G016082E0LogH6_exact hBridge32
theorem q11EdgeS004G016082E0LogH4_exact : hsum (q11EdgeS004G016082E0LogY ^ 2) 4 2 = q11EdgeS004G016082E0LogH4 := by
  have hBridge1 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt2 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge6 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge8 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogH4 = N3.frac (67885987186206435672634388) (604940512688829907697302371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67215612520981100855255819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74486073913926090819841 : Int) * (1 : Int) * (67215612520981100855255819 : Int) = (74486073913926090819841 : Int) * 6110510229180100077750529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH5) = N3.frac (74486073913926090819841) (67215612520981100855255819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67215612520981100855255819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (604940512688829907697302371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67215612520981100855255819 + (74486073913926090819841 : Int) * 9) * (604940512688829907697302371 : Int) = (67885987186206435672634388 : Int) * 9 * 67215612520981100855255819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH5)) = N3.frac (67885987186206435672634388) (604940512688829907697302371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (604940512688829907697302371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (604940512688829907697302371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67885987186206435672634388 : Int) * 604940512688829907697302371 = (67885987186206435672634388 : Int) * 604940512688829907697302371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH5)) = q11EdgeS004G016082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 4 1 q11EdgeS004G016082E0LogH5 q11EdgeS004G016082E0LogH4 q11EdgeS004G016082E0LogH5_exact hBridge32
theorem q11EdgeS004G016082E0LogH3_exact : hsum (q11EdgeS004G016082E0LogY ^ 2) 3 3 = q11EdgeS004G016082E0LogH3 := by
  have hBridge1 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt2 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge6 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge8 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogH3 = N3.frac (3731891115445450562753014916208600655072229403250415) (25875466335813844948766365806158323813524718527429813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E0LogH4 = N3.frac (67885987186206435672634388) (604940512688829907697302371) := rfl
  have hInt19 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (604940512688829907697302371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3696495190830549278395195115165474830503531218204259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74486073913926090819841 : Int) * (67885987186206435672634388 : Int) * (3696495190830549278395195115165474830503531218204259 : Int) = (5056560659271612051117114434732260652671169292308 : Int) * 6110510229180100077750529 * 604940512688829907697302371 := rfl
  have hBridge23 : ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH4) = N3.frac (5056560659271612051117114434732260652671169292308) (3696495190830549278395195115165474830503531218204259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3696495190830549278395195115165474830503531218204259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25875466335813844948766365806158323813524718527429813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3696495190830549278395195115165474830503531218204259 + (5056560659271612051117114434732260652671169292308 : Int) * 7) * (25875466335813844948766365806158323813524718527429813 : Int) = (3731891115445450562753014916208600655072229403250415 : Int) * 7 * 3696495190830549278395195115165474830503531218204259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH4)) = N3.frac (3731891115445450562753014916208600655072229403250415) (25875466335813844948766365806158323813524718527429813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25875466335813844948766365806158323813524718527429813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25875466335813844948766365806158323813524718527429813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3731891115445450562753014916208600655072229403250415 : Int) * 25875466335813844948766365806158323813524718527429813 = (3731891115445450562753014916208600655072229403250415 : Int) * 25875466335813844948766365806158323813524718527429813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH4)) = q11EdgeS004G016082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 3 2 q11EdgeS004G016082E0LogH4 q11EdgeS004G016082E0LogH3 q11EdgeS004G016082E0LogH4_exact hBridge32
theorem q11EdgeS004G016082E0LogH2_exact : hsum (q11EdgeS004G016082E0LogY ^ 2) 2 4 = q11EdgeS004G016082E0LogH2 := by
  have hBridge1 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt2 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge6 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge8 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogH2 = N3.frac (159502171317114791681365472071686576150897816174263793001296764895156838541152) (790561508648979110490840641980885908141445170306713127388457532025344855605385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E0LogH3 = N3.frac (3731891115445450562753014916208600655072229403250415) (25875466335813844948766365806158323813524718527429813) := rfl
  have hInt19 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25875466335813844948766365806158323813524718527429813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158112301729795822098168128396177181628289034061342625477691506405068971121077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74486073913926090819841 : Int) * (3731891115445450562753014916208600655072229403250415 : Int) * (158112301729795822098168128396177181628289034061342625477691506405068971121077 : Int) = (277973917463793916639468735101878904521756422584233504721051698017573484015 : Int) * 6110510229180100077750529 * 25875466335813844948766365806158323813524718527429813 := rfl
  have hBridge23 : ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH3) = N3.frac (277973917463793916639468735101878904521756422584233504721051698017573484015) (158112301729795822098168128396177181628289034061342625477691506405068971121077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158112301729795822098168128396177181628289034061342625477691506405068971121077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (790561508648979110490840641980885908141445170306713127388457532025344855605385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158112301729795822098168128396177181628289034061342625477691506405068971121077 + (277973917463793916639468735101878904521756422584233504721051698017573484015 : Int) * 5) * (790561508648979110490840641980885908141445170306713127388457532025344855605385 : Int) = (159502171317114791681365472071686576150897816174263793001296764895156838541152 : Int) * 5 * 158112301729795822098168128396177181628289034061342625477691506405068971121077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH3)) = N3.frac (159502171317114791681365472071686576150897816174263793001296764895156838541152) (790561508648979110490840641980885908141445170306713127388457532025344855605385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (790561508648979110490840641980885908141445170306713127388457532025344855605385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790561508648979110490840641980885908141445170306713127388457532025344855605385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159502171317114791681365472071686576150897816174263793001296764895156838541152 : Int) * 790561508648979110490840641980885908141445170306713127388457532025344855605385 = (159502171317114791681365472071686576150897816174263793001296764895156838541152 : Int) * 790561508648979110490840641980885908141445170306713127388457532025344855605385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH3)) = q11EdgeS004G016082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 2 3 q11EdgeS004G016082E0LogH3 q11EdgeS004G016082E0LogH2 q11EdgeS004G016082E0LogH3_exact hBridge32
theorem q11EdgeS004G016082E0LogH1_exact : hsum (q11EdgeS004G016082E0LogY ^ 2) 1 5 = q11EdgeS004G016082E0LogH1 := by
  have hBridge1 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt2 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge6 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge8 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogH1 = N3.frac (1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387) (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E0LogH2 = N3.frac (159502171317114791681365472071686576150897816174263793001296764895156838541152) (790561508648979110490840641980885908141445170306713127388457532025344855605385) := rfl
  have hInt19 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790561508648979110490840641980885908141445170306713127388457532025344855605385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74486073913926090819841 : Int) * (159502171317114791681365472071686576150897816174263793001296764895156838541152 : Int) * (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) = (11880690522158314431685272569720687222618895986897679010563363401013609210281551789182629122096596832 : Int) * 6110510229180100077750529 * 790561508648979110490840641980885908141445170306713127388457532025344855605385 := rfl
  have hBridge23 : ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH2) = N3.frac (11880690522158314431685272569720687222618895986897679010563363401013609210281551789182629122096596832) (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 + (11880690522158314431685272569720687222618895986897679010563363401013609210281551789182629122096596832 : Int) * 3) * (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) = (1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387 : Int) * 3 * 4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH2)) = N3.frac (1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387) (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387 : Int) * 4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 = (1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387 : Int) * 4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH2)) = q11EdgeS004G016082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 1 4 q11EdgeS004G016082E0LogH2 q11EdgeS004G016082E0LogH1 q11EdgeS004G016082E0LogH2_exact hBridge32
theorem q11EdgeS004G016082E0LogH0_exact : hsum (q11EdgeS004G016082E0LogY ^ 2) 0 6 = q11EdgeS004G016082E0LogH0 := by
  have hBridge1 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt2 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge6 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge8 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082E0LogH0 = N3.frac (29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252) (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082E0LogH1 = N3.frac (1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387) (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665) := rfl
  have hInt19 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74486073913926090819841 : Int) * (1622125418987371319176971804545964592027059633577424063707482582086901587424934634283415552204529596387 : Int) * (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) = (120825753856351669152947176493929799511448167922505202165576682123392825788541798780233956663109665424168922301162785661514467 : Int) * 6110510229180100077750529 * 4830734185395639014235859595928731714413322212771579154090757656057663934643959247482698769247298998665 := rfl
  have hBridge23 : ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH1) = N3.frac (120825753856351669152947176493929799511448167922505202165576682123392825788541798780233956663109665424168922301162785661514467) (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 + (120825753856351669152947176493929799511448167922505202165576682123392825788541798780233956663109665424168922301162785661514467 : Int) * 1) * (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) = (29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252 : Int) * 1 * 29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH1)) = N3.frac (29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252) (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252 : Int) * 29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 = (29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252 : Int) * 29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082E0LogY ^ 2) * q11EdgeS004G016082E0LogH1)) = q11EdgeS004G016082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 0 5 q11EdgeS004G016082E0LogH1 q11EdgeS004G016082E0LogH0 q11EdgeS004G016082E0LogH1_exact hBridge32
theorem q11EdgeS004G016082E0LogP0_exact : (q11EdgeS004G016082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082E0LogP0 := by
  have hBridge1 : q11EdgeS004G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082E0LogP1_exact : (q11EdgeS004G016082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082E0LogP1 := by
  have hBridge1 : q11EdgeS004G016082E0LogP1 = N3.frac (74486073913926090819841) (6110510229180100077750529) := rfl
  have hBridge2 : q11EdgeS004G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt4 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge8 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge10 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74486073913926090819841 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 1 * 6110510229180100077750529 := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogP0 * (q11EdgeS004G016082E0LogY ^ 2)) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74486073913926090819841 : Int) * 6110510229180100077750529 = (74486073913926090819841 : Int) * 6110510229180100077750529 := rfl
  have hBridge19 : (q11EdgeS004G016082E0LogP0 * (q11EdgeS004G016082E0LogY ^ 2)) = q11EdgeS004G016082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 0 q11EdgeS004G016082E0LogP0 q11EdgeS004G016082E0LogP1 q11EdgeS004G016082E0LogP0_exact hBridge19
theorem q11EdgeS004G016082E0LogP2_exact : (q11EdgeS004G016082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082E0LogP2 := by
  have hBridge1 : q11EdgeS004G016082E0LogP2 = N3.frac (5548175207110860870083512630022259775519265281) (37338335260914639175709041567328028590944759779841) := rfl
  have hBridge2 : q11EdgeS004G016082E0LogP1 = N3.frac (74486073913926090819841) (6110510229180100077750529) := rfl
  have hBridge3 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt4 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge8 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge10 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge9.trans hBridge8
  have hInt11 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37338335260914639175709041567328028590944759779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74486073913926090819841 : Int) * (74486073913926090819841 : Int) * (37338335260914639175709041567328028590944759779841 : Int) = (5548175207110860870083512630022259775519265281 : Int) * 6110510229180100077750529 * 6110510229180100077750529 := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogP1 * (q11EdgeS004G016082E0LogY ^ 2)) = N3.frac (5548175207110860870083512630022259775519265281) (37338335260914639175709041567328028590944759779841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37338335260914639175709041567328028590944759779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37338335260914639175709041567328028590944759779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5548175207110860870083512630022259775519265281 : Int) * 37338335260914639175709041567328028590944759779841 = (5548175207110860870083512630022259775519265281 : Int) * 37338335260914639175709041567328028590944759779841 := rfl
  have hBridge19 : (q11EdgeS004G016082E0LogP1 * (q11EdgeS004G016082E0LogY ^ 2)) = q11EdgeS004G016082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 1 q11EdgeS004G016082E0LogP1 q11EdgeS004G016082E0LogP2 q11EdgeS004G016082E0LogP1_exact hBridge19
theorem q11EdgeS004G016082E0LogP3_exact : (q11EdgeS004G016082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082E0LogP3 := by
  have hBridge1 : q11EdgeS004G016082E0LogP3 = N3.frac (413261788564271780080274819358657991276289174341610827558571257240321) (228156279552374923662580271855955529045150121300638709203018046760561285889) := rfl
  have hBridge2 : q11EdgeS004G016082E0LogP2 = N3.frac (5548175207110860870083512630022259775519265281) (37338335260914639175709041567328028590944759779841) := rfl
  have hBridge3 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt4 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge8 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge10 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge9.trans hBridge8
  have hInt11 : (37338335260914639175709041567328028590944759779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228156279552374923662580271855955529045150121300638709203018046760561285889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5548175207110860870083512630022259775519265281 : Int) * (74486073913926090819841 : Int) * (228156279552374923662580271855955529045150121300638709203018046760561285889 : Int) = (413261788564271780080274819358657991276289174341610827558571257240321 : Int) * 37338335260914639175709041567328028590944759779841 * 6110510229180100077750529 := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogP2 * (q11EdgeS004G016082E0LogY ^ 2)) = N3.frac (413261788564271780080274819358657991276289174341610827558571257240321) (228156279552374923662580271855955529045150121300638709203018046760561285889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228156279552374923662580271855955529045150121300638709203018046760561285889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228156279552374923662580271855955529045150121300638709203018046760561285889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413261788564271780080274819358657991276289174341610827558571257240321 : Int) * 228156279552374923662580271855955529045150121300638709203018046760561285889 = (413261788564271780080274819358657991276289174341610827558571257240321 : Int) * 228156279552374923662580271855955529045150121300638709203018046760561285889 := rfl
  have hBridge19 : (q11EdgeS004G016082E0LogP2 * (q11EdgeS004G016082E0LogY ^ 2)) = q11EdgeS004G016082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 2 q11EdgeS004G016082E0LogP2 q11EdgeS004G016082E0LogP3 q11EdgeS004G016082E0LogP2_exact hBridge19
theorem q11EdgeS004G016082E0LogP4_exact : (q11EdgeS004G016082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082E0LogP4 := by
  have hBridge1 : q11EdgeS004G016082E0LogP4 = N3.frac (30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961) (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281) := rfl
  have hBridge2 : q11EdgeS004G016082E0LogP3 = N3.frac (413261788564271780080274819358657991276289174341610827558571257240321) (228156279552374923662580271855955529045150121300638709203018046760561285889) := rfl
  have hBridge3 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt4 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge8 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge10 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge9.trans hBridge8
  have hInt11 : (228156279552374923662580271855955529045150121300638709203018046760561285889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413261788564271780080274819358657991276289174341610827558571257240321 : Int) * (74486073913926090819841 : Int) * (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 : Int) = (30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961 : Int) * 228156279552374923662580271855955529045150121300638709203018046760561285889 * 6110510229180100077750529 := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogP3 * (q11EdgeS004G016082E0LogY ^ 2)) = N3.frac (30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961) (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961 : Int) * 1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 = (30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961 : Int) * 1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 := rfl
  have hBridge19 : (q11EdgeS004G016082E0LogP3 * (q11EdgeS004G016082E0LogY ^ 2)) = q11EdgeS004G016082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 3 q11EdgeS004G016082E0LogP3 q11EdgeS004G016082E0LogP4 q11EdgeS004G016082E0LogP3_exact hBridge19
theorem q11EdgeS004G016082E0LogP5_exact : (q11EdgeS004G016082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082E0LogP5 := by
  have hBridge1 : q11EdgeS004G016082E0LogP5 = N3.frac (2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201) (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649) := rfl
  have hBridge2 : q11EdgeS004G016082E0LogP4 = N3.frac (30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961) (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281) := rfl
  have hBridge3 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt4 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge8 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge10 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge9.trans hBridge8
  have hInt11 : (1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30782248128799643910659875719237404554946232401333552080419051356174166141910379982052008961 : Int) * (74486073913926090819841 : Int) * (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 : Int) = (2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201 : Int) * 1394151280056461475969945049330081302860987651593529337399930059468301279839526478349985214789985281 * 6110510229180100077750529 := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogP4 * (q11EdgeS004G016082E0LogY ^ 2)) = N3.frac (2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201) (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201 : Int) * 8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 = (2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201 : Int) * 8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 := rfl
  have hBridge19 : (q11EdgeS004G016082E0LogP4 * (q11EdgeS004G016082E0LogY ^ 2)) = q11EdgeS004G016082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 4 q11EdgeS004G016082E0LogP4 q11EdgeS004G016082E0LogP5 q11EdgeS004G016082E0LogP4_exact hBridge19
theorem q11EdgeS004G016082E0LogP6_exact : (q11EdgeS004G016082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082E0LogP6 := by
  have hBridge1 : q11EdgeS004G016082E0LogP6 = N3.frac (170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041) (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321) := rfl
  have hBridge2 : q11EdgeS004G016082E0LogP5 = N3.frac (2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201) (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649) := rfl
  have hBridge3 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hInt4 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge8 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge10 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge9.trans hBridge8
  have hInt11 : (8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2292848809358583377703641021818963219338139673906209584125153486717187778580753426784587880626710714237193568595201 : Int) * (74486073913926090819841 : Int) * (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 : Int) = (170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041 : Int) * 8518975657809538300392955162738588126702075339095129952896862899795959635287505771634913654624018284712013290208079499963649 * 6110510229180100077750529 := rfl
  have hBridge15 : (q11EdgeS004G016082E0LogP5 * (q11EdgeS004G016082E0LogY ^ 2)) = N3.frac (170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041) (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041 : Int) * 52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 = (170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041 : Int) * 52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 := rfl
  have hBridge19 : (q11EdgeS004G016082E0LogP5 * (q11EdgeS004G016082E0LogY ^ 2)) = q11EdgeS004G016082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0LogY ^ 2) 5 q11EdgeS004G016082E0LogP5 q11EdgeS004G016082E0LogP6 q11EdgeS004G016082E0LogP5_exact hBridge19
def q11EdgeS004G016082E0LogPositive : QI := ⟨((1768029353761 : Rat) / 1099511627776), ((442007338441 : Rat) / 274877906944)⟩
theorem q11EdgeS004G016082E0LogPositive_exact : logPos q11EdgeS004G016082E0LogArgument q11EdgeS004G016082E0LogK = q11EdgeS004G016082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082E0LogArgument q11EdgeS004G016082E0LogK q11EdgeS004G016082E0LogDown q11EdgeS004G016082E0LogUp q11EdgeS004G016082E0LogY q11EdgeS004G016082E0LogH0 q11EdgeS004G016082E0LogP6 q11EdgeS004G016082E0LogPositive
    q11EdgeS004G016082E0LogDown_exact q11EdgeS004G016082E0LogUp_exact q11EdgeS004G016082E0LogY_exact q11EdgeS004G016082E0LogH0_exact q11EdgeS004G016082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E0LogDown = N3.frac (1372432997247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082E0LogUp = N3.frac (10722132791) (8589934592) := rfl
  have hBridge6 : q11EdgeS004G016082E0LogY = N3.frac (272921369471) (2471944625023) := rfl
  have hBridge7 : q11EdgeS004G016082E0LogH0 = N3.frac (29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252) (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785) := rfl
  have hBridge8 : q11EdgeS004G016082E0LogP6 = N3.frac (170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041) (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1372432997247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372432997246 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2471944625023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2471944625022 rfl
  have hInt15 : (0 : Int) * 2471944625023 ≤ (272921369471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272921369471 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G016082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272921369471 : Int) * (29639076408166401880014536815383137658534139217887130488953206629916392962059749297495209769935333021951294972872158253035558252 : Int) * (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 : Int) = (8089137323172382169144116413042113029328049645751924512151586990673618645437932923199322840473169931461396328658147224625899500994834924692 : Int) * 2471944625023 * 29518250654310050210861589638889207859022691049964625286787629947793000136271207498714975813272223356527126050570995467374043785 := rfl
  have hBridge21 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0) = N3.frac (8089137323172382169144116413042113029328049645751924512151586990673618645437932923199322840473169931461396328658147224625899500994834924692) (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8089137323172382169144116413042113029328049645751924512151586990673618645437932923199322840473169931461396328658147224625899500994834924692 : Int) * (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 : Int) = (16178274646344764338288232826084226058656099291503849024303173981347237290875865846398645680946339862922792657316294449251799001989669849384 : Int) * 1 * 72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) = N3.frac (16178274646344764338288232826084226058656099291503849024303173981347237290875865846398645680946339862922792657316294449251799001989669849384) (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (128677789126406412930677890238629671904405741382051865519989792020614588020846773693441826058826331596302832201627499397142905130030779949213937771074420606592383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272921369471 : Int) * (170785305887340873826236952554034059934476185307373126988822744082789347654130158120276642326039604181613524730301438525966855164748183041 : Int) * (128677789126406412930677890238629671904405741382051865519989792020614588020846773693441826058826331596302832201627499397142905130030779949213937771074420606592383 : Int) = (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311 : Int) * 2471944625023 * 52055287899181455696644789022167857727353370892894794514036984848231273534024838603396811435833925662181308738417766658571203429317775381129190520321 := rfl
  have hBridge31 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) = N3.frac (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311) (128677789126406412930677890238629671904405741382051865519989792020614588020846773693441826058826331596302832201627499397142905130030779949213937771074420606592383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2471944625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272921369471 : Int) * (272921369471 : Int) * (6110510229180100077750529 : Int) = (74486073913926090819841 : Int) * 2471944625023 * 2471944625023 := rfl
  have hBridge36 : (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) = N3.frac (74486073913926090819841) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G016082E0LogY ^ 2) = (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogY) := pow_two q11EdgeS004G016082E0LogY
  have hBridge38 : (q11EdgeS004G016082E0LogY ^ 2) = N3.frac (74486073913926090819841) (6110510229180100077750529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6110510229180100077750529 - (74486073913926090819841 : Int) * 1) * (6110510229180100077750529 : Int) = (6036024155266173986930688 : Int) * 1 * 6110510229180100077750529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2)) = N3.frac (6036024155266173986930688) (6110510229180100077750529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (128677789126406412930677890238629671904405741382051865519989792020614588020846773693441826058826331596302832201627499397142905130030779949213937771074420606592383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6110510229180100077750529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (127109228899442163907402681080360163408441430450581655644401253370103456494471083534707072725095068269342009970604112060661962952044710516520488206910108546891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6036024155266173986930688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311 : Int) * 6110510229180100077750529 * (127109228899442163907402681080360163408441430450581655644401253370103456494471083534707072725095068269342009970604112060661962952044710516520488206910108546891776 : Int) = (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311 : Int) * 128677789126406412930677890238629671904405741382051865519989792020614588020846773693441826058826331596302832201627499397142905130030779949213937771074420606592383 * (6036024155266173986930688 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))) = N3.frac (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311) (127109228899442163907402681080360163408441430450581655644401253370103456494471083534707072725095068269342009970604112060661962952044710516520488206910108546891776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127109228899442163907402681080360163408441430450581655644401253370103456494471083534707072725095068269342009970604112060661962952044710516520488206910108546891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311 : Int) * (63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 : Int) = (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311 : Int) * 1 * 127109228899442163907402681080360163408441430450581655644401253370103456494471083534707072725095068269342009970604112060661962952044710516520488206910108546891776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2)))) = N3.frac (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311) (63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G016082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G016082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G016082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((10722132791 : Int) * 1099511627776 - (1372432997247 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G016082E0LogUp - q11EdgeS004G016082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1372432997247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1372432997247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1372432997247 : Int) = (1 : Int) * 1099511627776 * (1372432997247 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G016082E0LogUp - q11EdgeS004G016082E0LogDown) / q11EdgeS004G016082E0LogDown) = N3.frac (1) (1372432997247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16178274646344764338288232826084226058656099291503849024303173981347237290875865846398645680946339862922792657316294449251799001989669849384 : Int) * 63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 - (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311 : Int) * 72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055) * (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) = (16275409425924050319693220136256100767059984552054832377006772059649058186972095769958319693240394800126602468161337013215063957343206132565115587248358084138701827 : Int) * 72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 * 63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) = N3.frac (16275409425924050319693220136256100767059984552054832377006772059649058186972095769958319693240394800126602468161337013215063957343206132565115587248358084138701827) (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G016082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16275409425924050319693220136256100767059984552054832377006772059649058186972095769958319693240394800126602468161337013215063957343206132565115587248358084138701827 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640) * (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 : Int) = (11256899893199410437557572165075011943085955165851476087040504941962646674337652788103109152992186021011236238031703430799052278725621531523743475850765687705076391146744708028051 : Int) * 73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) + ((q11EdgeS004G016082E0LogK : Rat) * L2.lo)) = N3.frac (11256899893199410437557572165075011943085955165851476087040504941962646674337652788103109152992186021011236238031703430799052278725621531523743475850765687705076391146744708028051) (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16178274646344764338288232826084226058656099291503849024303173981347237290875865846398645680946339862922792657316294449251799001989669849384 : Int) * 63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 + (46610959568296710127250408781592626762895333021124242891373093825147030563375924003467672356996371657028741367849194533148193705918183438408697341311 : Int) * 72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055) * (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) = (16275409426031721636295985536650049211345463519877120596285569060728130033708185410559718077688405123271264086689073405774795596714778460025786590991082174997130237 : Int) * 72967481045003381467268554281657684899313350674753183811962951747532052788279117921842416641093720631671949044606574325637763294595008632055 * 63554614449721081953701340540180081704220715225290827822200626685051728247235541767353536362547534134671004985302056030330981476022355258260244103455054273445888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) = N3.frac (16275409426031721636295985536650049211345463519877120596285569060728130033708185410559718077688405123271264086689073405774795596714778460025786590991082174997130237) (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1372432997247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((16275409426031721636295985536650049211345463519877120596285569060728130033708185410559718077688405123271264086689073405774795596714778460025786590991082174997130237 : Int) * 1372432997247 + (1 : Int) * 73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640) * (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) = (16275409426085207365534989598962383024267305956879296407528960114781549978893341884661035099315121396515271118118874618864444865094973864432037219366892551065103357 : Int) * 73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 * 1372432997247 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) + ((q11EdgeS004G016082E0LogUp - q11EdgeS004G016082E0LogDown) / q11EdgeS004G016082E0LogDown)) = N3.frac (16275409426085207365534989598962383024267305956879296407528960114781549978893341884661035099315121396515271118118874618864444865094973864432037219366892551065103357) (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G016082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16275409426085207365534989598962383024267305956879296407528960114781549978893341884661035099315121396515271118118874618864444865094973864432037219366892551065103357 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640) * (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 : Int) = (11256899893214779571124293186926087874303184198508363143320539761308398780450183454678081772842901724772456723619302461246103415626314994019259890429026691921554995833384605886829 : Int) * 73405579689427849656525048323907994368374926085210906134641723821234746125557050741293334498742401925545010758023874715032283604805820323290581939490587685830000640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) + ((q11EdgeS004G016082E0LogUp - q11EdgeS004G016082E0LogDown) / q11EdgeS004G016082E0LogDown)) + ((q11EdgeS004G016082E0LogK : Rat) * L2.hi)) = N3.frac (11256899893214779571124293186926087874303184198508363143320539761308398780450183454678081772842901724772456723619302461246103415626314994019259890429026691921554995833384605886829) (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1768029353761 : Int) * 7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 ≤ (11256899893199410437557572165075011943085955165851476087040504941962646674337652788103109152992186021011236238031703430799052278725621531523743475850765687705076391146744708028051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 999929140829730661996638874255035110942127320610859748248826023387333623215951945709418220761091335563942343886425653943935834691554702957803314480889644280949207436210078744576 rfl
  have hInt114 : (11256899893199410437557572165075011943085955165851476087040504941962646674337652788103109152992186021011236238031703430799052278725621531523743475850765687705076391146744708028051 : Int) * 1099511627776 < ((1768029353761 : Int)+1) * 7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6000572462242230708140103557758285274835815917190778486332332025360181685694136664109358338948686680101589840525946431153594874079752319450737596191354206983050792563789921255423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) + ((q11EdgeS004G016082E0LogK : Rat) * L2.lo))) = N3.frac (1768029353761) 1099511627776 := root129_rdn_cert (1768029353761 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1768029353764 : Int)-1) * 7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 < (11256899893214779571124293186926087874303184198508363143320539761308398780450183454678081772842901724772456723619302461246103415626314994019259890429026691921554995833384605886829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3897467000137999360077715799858901092165990192453590787892503468661175641962234720763538662446477037091035781498261996541763028795800752811734782581192063437605702087585828962303 rfl
  have hInt118 : (11256899893214779571124293186926087874303184198508363143320539761308398780450183454678081772842901724772456723619302461246103415626314994019259890429026691921554995833384605886829 : Int) * 1099511627776 ≤ (1768029353764 : Int) * 7000501603071961370136742432013320385777943237801638234581158048747515308910088609818776559709778015665532184412372085097530708771307022408540910672243851264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3103034602933962010059026632154419293611953045348047446688654580086339666947853889055237897263300978574496402914110088555767679975506269596806128091051787826394297912414171037696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) + ((q11EdgeS004G016082E0LogUp - q11EdgeS004G016082E0LogDown) / q11EdgeS004G016082E0LogDown)) + ((q11EdgeS004G016082E0LogK : Rat) * L2.hi))) = N3.frac (1768029353764) 1099511627776 := root129_rup_cert (1768029353764 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G016082E0LogPositive.lo = N3.frac (1768029353761) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G016082E0LogPositive.hi = N3.frac (442007338441) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1768029353761 : Int) * 1099511627776 = (1768029353761 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) + ((q11EdgeS004G016082E0LogK : Rat) * L2.lo))) = q11EdgeS004G016082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1768029353764 : Int) * 274877906944 = (442007338441 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082E0LogY * q11EdgeS004G016082E0LogP6) / ((1 : Rat) - (q11EdgeS004G016082E0LogY ^ 2))))) + ((q11EdgeS004G016082E0LogUp - q11EdgeS004G016082E0LogDown) / q11EdgeS004G016082E0LogDown)) + ((q11EdgeS004G016082E0LogK : Rat) * L2.hi))) = q11EdgeS004G016082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G016082E0LogValue : QI := ⟨((1768029353761 : Rat) / 1099511627776), ((442007338441 : Rat) / 274877906944)⟩
theorem q11EdgeS004G016082E0LogValue_exact : logI q11EdgeS004G016082E0LogArgument = q11EdgeS004G016082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082E0LogArgument q11EdgeS004G016082E0LogK q11EdgeS004G016082E0LogPositive q11EdgeS004G016082E0LogValue q11EdgeS004G016082E0LogK_exact q11EdgeS004G016082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E0LogArgument = N3.frac (72546270312761309619230321631053) (14529938423335495482160407031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14529938423335495482160407031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14529938423335495482160407031249 rfl
  have hInt7 : (0 : Int) * 14529938423335495482160407031250 < (72546270312761309619230321631053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72546270312761309619230321631052 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082E0LogPositive.lo = N3.frac (1768029353761) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082E0LogPositive.hi = N3.frac (442007338441) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G016082E0LogValue.lo = N3.frac (1768029353761) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082E0LogValue.hi = N3.frac (442007338441) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1768029353761 : Int) * 1099511627776 = (1768029353761 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082E0LogPositive.lo = q11EdgeS004G016082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (442007338441 : Int) * 274877906944 = (442007338441 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G016082E0LogPositive.hi = q11EdgeS004G016082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082E0AtanMagnitude : Rat := ((11381132437436441 : Rat) / 3944916357421875)
def q11EdgeS004G016082E0AtanReduced : Rat := ((3944916357421875 : Rat) / 11381132437436441)
def q11EdgeS004G016082E0AtanRatio : Rat := ((4398532992251059 : Rat) / 49469446107167639)
def q11EdgeS004G016082E0AtanDown : Rat := ((97762124921 : Rat) / 1099511627776)
def q11EdgeS004G016082E0AtanUp : Rat := ((48881062461 : Rat) / 549755813888)
def q11EdgeS004G016082E0AtanIndex : Nat := 1
theorem q11EdgeS004G016082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082E0AtanArgument = q11EdgeS004G016082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082E0AtanArgument = N3.frac (11381132437436441) (3944916357421875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (0 : Int) * 3944916357421875 ≤ (11381132437436441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11381132437436441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082E0AtanMagnitude = N3.frac (11381132437436441) (3944916357421875) := rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11381132437436441 : Int) * 3944916357421875 = (11381132437436441 : Int) * 3944916357421875 := rfl
  have hBridge11 : q11EdgeS004G016082E0AtanArgument = q11EdgeS004G016082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082E0AtanMagnitude = q11EdgeS004G016082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G016082E0AtanMagnitude = N3.frac (11381132437436441) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (1 : Int) * 3944916357421875 < (11381132437436441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7436216080014565 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11381132437436441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11381132437436441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3944916357421875 * (11381132437436441 : Int) = (3944916357421875 : Int) * 1 * (11381132437436441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082E0AtanMagnitude) = N3.frac (3944916357421875) (11381132437436441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082E0AtanReduced = N3.frac (3944916357421875) (11381132437436441) := rfl
  have hInt14 : (11381132437436441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11381132437436441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3944916357421875 : Int) * 11381132437436441 = (3944916357421875 : Int) * 11381132437436441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082E0AtanMagnitude) = q11EdgeS004G016082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082E0AtanIndex_exact : atIdx q11EdgeS004G016082E0AtanReduced = q11EdgeS004G016082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G016082E0AtanReduced = N3.frac (3944916357421875) (11381132437436441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11381132437436441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11381132437436440 rfl
  have hInt12 : (1 : Int) * 11381132437436441 ≤ (3944916357421875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20178198421938559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11381132437436441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11381132437436440 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3944916357421875 : Int) * 8 < (3 : Int) * 11381132437436441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2584066452934322 rfl
  have hBridge25 : q11EdgeS004G016082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G016082E0AtanIndex]
theorem q11EdgeS004G016082E0AtanRatio_exact : (q11EdgeS004G016082E0AtanReduced - (q11EdgeS004G016082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082E0AtanReduced * ((q11EdgeS004G016082E0AtanIndex : Rat) / 4)) = q11EdgeS004G016082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G016082E0AtanReduced = N3.frac (3944916357421875) (11381132437436441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G016082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G016082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11381132437436441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45524529749745764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3944916357421875 : Int) * 4 - (1 : Int) * 11381132437436441) * (45524529749745764 : Int) = (4398532992251059 : Int) * 11381132437436441 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082E0AtanReduced - ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (4398532992251059) (45524529749745764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11381132437436441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45524529749745764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3944916357421875 : Int) * (1 : Int) * (45524529749745764 : Int) = (3944916357421875 : Int) * 11381132437436441 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082E0AtanReduced * ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944916357421875) (45524529749745764) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45524529749745764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45524529749745764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 45524529749745764 + (3944916357421875 : Int) * 1) * (45524529749745764 : Int) = (49469446107167639 : Int) * 1 * 45524529749745764 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082E0AtanReduced * ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (49469446107167639) (45524529749745764) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45524529749745764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45524529749745764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49469446107167639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49469446107167639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4398532992251059 : Int) * 45524529749745764 * (49469446107167639 : Int) = (4398532992251059 : Int) * 45524529749745764 * (49469446107167639 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082E0AtanReduced - ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082E0AtanReduced * ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4398532992251059) (49469446107167639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082E0AtanRatio = N3.frac (4398532992251059) (49469446107167639) := rfl
  have hInt35 : (49469446107167639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49469446107167639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4398532992251059 : Int) * 49469446107167639 = (4398532992251059 : Int) * 49469446107167639 := rfl
  have hBridge38 : ((q11EdgeS004G016082E0AtanReduced - ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082E0AtanReduced * ((q11EdgeS004G016082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082E0AtanDown_exact : rdn q11EdgeS004G016082E0AtanRatio = q11EdgeS004G016082E0AtanDown := by
  have hBridge1 : q11EdgeS004G016082E0AtanRatio = N3.frac (4398532992251059) (49469446107167639) := rfl
  have hInt2 : 0 < (49469446107167639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97762124921 : Int) * 49469446107167639 ≤ (4398532992251059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34801998143183265 rfl
  have hInt4 : (4398532992251059 : Int) * 1099511627776 < ((97762124921 : Int)+1) * 49469446107167639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14667447963984373 rfl
  have hBridge5 : (rdn q11EdgeS004G016082E0AtanRatio) = N3.frac (97762124921) 1099511627776 := root129_rdn_cert (97762124921 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97762124921 : Int) * 1099511627776 = (97762124921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082E0AtanRatio) = q11EdgeS004G016082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082E0AtanUp_exact : rup q11EdgeS004G016082E0AtanRatio = q11EdgeS004G016082E0AtanUp := by
  have hBridge1 : q11EdgeS004G016082E0AtanRatio = N3.frac (4398532992251059) (49469446107167639) := rfl
  have hInt2 : 0 < (49469446107167639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97762124922 : Int)-1) * 49469446107167639 < (4398532992251059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34801998143183264 rfl
  have hInt4 : (4398532992251059 : Int) * 1099511627776 ≤ (97762124922 : Int) * 49469446107167639 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14667447963984374 rfl
  have hBridge5 : (rup q11EdgeS004G016082E0AtanRatio) = N3.frac (97762124922) 1099511627776 := root129_rup_cert (97762124922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082E0AtanUp = N3.frac (48881062461) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97762124922 : Int) * 549755813888 = (48881062461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082E0AtanRatio) = q11EdgeS004G016082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082E0AtanH0 : Rat := ((8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G016082E0AtanH1 : Rat := ((2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G016082E0AtanH2 : Rat := ((1217552994942654945180562797636084213453781611433557910435217886319406822293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G016082E0AtanH3 : Rat := ((143804741275256575374599061637806678101196829289695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G016082E0AtanH4 : Rat := ((13212167118139298038461767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G016082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082E0AtanP1 : Rat := ((9557433069069209256241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G016082E0AtanP2 : Rat := ((91344526869737684429562045988407432397450081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G016082E0AtanP3 : Rat := ((873019201783311887288923284547043540596991271530432596610935205521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G016082E0AtanP4 : Rat := ((8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G016082E0AtanP5 : Rat := ((79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G016082E0AtanP6 : Rat := ((762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G016082E0AtanH6_exact : hsum (-q11EdgeS004G016082E0AtanDown ^ 2) 6 0 = q11EdgeS004G016082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge8 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (-9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082E0AtanH5_exact : hsum (-q11EdgeS004G016082E0AtanDown ^ 2) 5 1 = q11EdgeS004G016082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge8 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (-9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9557433069069209256241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH6)) = q11EdgeS004G016082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E0AtanDown ^ 2) 5 0 q11EdgeS004G016082E0AtanH6 q11EdgeS004G016082E0AtanH5 q11EdgeS004G016082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfaea8e7edda27d8 : q11EdgeS004G016082E0AtanH4 = N3.frac (13212167118139298038461767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanH4_exact : hsum (-q11EdgeS004G016082E0AtanDown ^ 2) 4 2 = q11EdgeS004G016082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge8 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (-9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E0AtanH4 = N3.frac (13212167118139298038461767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfaea8e7edda27d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9557433069069209256241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9557433069069209256241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH5) = N3.frac (-9557433069069209256241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9557433069069209256241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212167118139298038461767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH5)) = N3.frac (13212167118139298038461767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212167118139298038461767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212167118139298038461767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH5)) = q11EdgeS004G016082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E0AtanDown ^ 2) 4 1 q11EdgeS004G016082E0AtanH5 q11EdgeS004G016082E0AtanH4 q11EdgeS004G016082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a69fcf2c67ae0305 : q11EdgeS004G016082E0AtanH3 = N3.frac (143804741275256575374599061637806678101196829289695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanH3_exact : hsum (-q11EdgeS004G016082E0AtanDown ^ 2) 3 3 = q11EdgeS004G016082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge8 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (-9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E0AtanH3 = N3.frac (143804741275256575374599061637806678101196829289695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a69fcf2c67ae0305
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E0AtanH4 = N3.frac (13212167118139298038461767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfaea8e7edda27d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9557433069069209256241 : Int) * (13212167118139298038461767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-126274402928973361080819543015048692105784637847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH4) = N3.frac (-126274402928973361080819543015048692105784637847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-126274402928973361080819543015048692105784637847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143804741275256575374599061637806678101196829289695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH4)) = N3.frac (143804741275256575374599061637806678101196829289695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143804741275256575374599061637806678101196829289695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143804741275256575374599061637806678101196829289695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH4)) = q11EdgeS004G016082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E0AtanDown ^ 2) 3 2 q11EdgeS004G016082E0AtanH4 q11EdgeS004G016082E0AtanH3 q11EdgeS004G016082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a6f0f3cd43c3775 : q11EdgeS004G016082E0AtanH2 = N3.frac (1217552994942654945180562797636084213453781611433557910435217886319406822293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanH2_exact : hsum (-q11EdgeS004G016082E0AtanDown ^ 2) 2 4 = q11EdgeS004G016082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge8 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (-9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E0AtanH2 = N3.frac (1217552994942654945180562797636084213453781611433557910435217886319406822293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a6f0f3cd43c3775
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E0AtanH3 = N3.frac (143804741275256575374599061637806678101196829289695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a69fcf2c67ae0305
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9557433069069209256241 : Int) * (143804741275256575374599061637806678101196829289695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1374404189753079044132474075751663602932945820249205508611042235275736495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH3) = N3.frac (-1374404189753079044132474075751663602932945820249205508611042235275736495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1374404189753079044132474075751663602932945820249205508611042235275736495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217552994942654945180562797636084213453781611433557910435217886319406822293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH3)) = N3.frac (1217552994942654945180562797636084213453781611433557910435217886319406822293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217552994942654945180562797636084213453781611433557910435217886319406822293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217552994942654945180562797636084213453781611433557910435217886319406822293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH3)) = q11EdgeS004G016082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E0AtanDown ^ 2) 2 3 q11EdgeS004G016082E0AtanH3 q11EdgeS004G016082E0AtanH2 q11EdgeS004G016082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31a4c55580a67c93 : q11EdgeS004G016082E0AtanH1 = N3.frac (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanH1_exact : hsum (-q11EdgeS004G016082E0AtanDown ^ 2) 1 5 = q11EdgeS004G016082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge8 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (-9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E0AtanH1 = N3.frac (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31a4c55580a67c93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E0AtanH2 = N3.frac (1217552994942654945180562797636084213453781611433557910435217886319406822293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a6f0f3cd43c3775
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9557433069069209256241 : Int) * (1217552994942654945180562797636084213453781611433557910435217886319406822293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11636681257209186068939076241360113668006214657615972580676250613699004982372270842352199788180613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH2) = N3.frac (-11636681257209186068939076241360113668006214657615972580676250613699004982372270842352199788180613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11636681257209186068939076241360113668006214657615972580676250613699004982372270842352199788180613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH2)) = N3.frac (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH2)) = q11EdgeS004G016082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E0AtanDown ^ 2) 1 4 q11EdgeS004G016082E0AtanH2 q11EdgeS004G016082E0AtanH1 q11EdgeS004G016082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7133a6e8b7714767 : q11EdgeS004G016082E0AtanH0 = N3.frac (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanH0_exact : hsum (-q11EdgeS004G016082E0AtanDown ^ 2) 0 6 = q11EdgeS004G016082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge8 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (-9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082E0AtanH0 = N3.frac (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7133a6e8b7714767
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082E0AtanH1 = N3.frac (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31a4c55580a67c93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9557433069069209256241 : Int) * (2455428345231441959097310994384472578698117508664317976708156806420964778294267564434169010623564667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23467592065444870207957322963704516361437514720127002703763186944228657801044283018912618894437008640277920761231236836747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH1) = N3.frac (-23467592065444870207957322963704516361437514720127002703763186944228657801044283018912618894437008640277920761231236836747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23467592065444870207957322963704516361437514720127002703763186944228657801044283018912618894437008640277920761231236836747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH1)) = N3.frac (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082E0AtanDown ^ 2)) * q11EdgeS004G016082E0AtanH1)) = q11EdgeS004G016082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082E0AtanDown ^ 2) 0 5 q11EdgeS004G016082E0AtanH1 q11EdgeS004G016082E0AtanH0 q11EdgeS004G016082E0AtanH1_exact hBridge33
theorem q11EdgeS004G016082E0AtanP0_exact : (q11EdgeS004G016082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_224156011511acde : q11EdgeS004G016082E0AtanP1 = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanP1_exact : (q11EdgeS004G016082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G016082E0AtanP1 = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_224156011511acde
  have hBridge2 : q11EdgeS004G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge10 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9557433069069209256241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0AtanP0 * (q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9557433069069209256241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9557433069069209256241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E0AtanP0 * (q11EdgeS004G016082E0AtanDown ^ 2)) = q11EdgeS004G016082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0AtanDown ^ 2) 0 q11EdgeS004G016082E0AtanP0 q11EdgeS004G016082E0AtanP1 q11EdgeS004G016082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad9ed0b3beda584b : q11EdgeS004G016082E0AtanP2 = N3.frac (91344526869737684429562045988407432397450081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanP2_exact : (q11EdgeS004G016082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G016082E0AtanP2 = N3.frac (91344526869737684429562045988407432397450081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad9ed0b3beda584b
  have hBridge2 : q11EdgeS004G016082E0AtanP1 = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_224156011511acde
  have hBridge3 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge10 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9557433069069209256241 : Int) * (9557433069069209256241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (91344526869737684429562045988407432397450081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0AtanP1 * (q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (91344526869737684429562045988407432397450081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91344526869737684429562045988407432397450081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (91344526869737684429562045988407432397450081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E0AtanP1 * (q11EdgeS004G016082E0AtanDown ^ 2)) = q11EdgeS004G016082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0AtanDown ^ 2) 1 q11EdgeS004G016082E0AtanP1 q11EdgeS004G016082E0AtanP2 q11EdgeS004G016082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab76c39c98111b02 : q11EdgeS004G016082E0AtanP3 = N3.frac (873019201783311887288923284547043540596991271530432596610935205521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanP3_exact : (q11EdgeS004G016082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G016082E0AtanP3 = N3.frac (873019201783311887288923284547043540596991271530432596610935205521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab76c39c98111b02
  have hBridge2 : q11EdgeS004G016082E0AtanP2 = N3.frac (91344526869737684429562045988407432397450081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad9ed0b3beda584b
  have hBridge3 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge10 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91344526869737684429562045988407432397450081 : Int) * (9557433069069209256241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (873019201783311887288923284547043540596991271530432596610935205521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0AtanP2 * (q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (873019201783311887288923284547043540596991271530432596610935205521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (873019201783311887288923284547043540596991271530432596610935205521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (873019201783311887288923284547043540596991271530432596610935205521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E0AtanP2 * (q11EdgeS004G016082E0AtanDown ^ 2)) = q11EdgeS004G016082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0AtanDown ^ 2) 2 q11EdgeS004G016082E0AtanP2 q11EdgeS004G016082E0AtanP3 q11EdgeS004G016082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ab0bfd139320576 : q11EdgeS004G016082E0AtanP4 = N3.frac (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanP4_exact : (q11EdgeS004G016082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G016082E0AtanP4 = N3.frac (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ab0bfd139320576
  have hBridge2 : q11EdgeS004G016082E0AtanP3 = N3.frac (873019201783311887288923284547043540596991271530432596610935205521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab76c39c98111b02
  have hBridge3 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge10 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (873019201783311887288923284547043540596991271530432596610935205521 : Int) * (9557433069069209256241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0AtanP3 * (q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E0AtanP3 * (q11EdgeS004G016082E0AtanDown ^ 2)) = q11EdgeS004G016082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0AtanDown ^ 2) 3 q11EdgeS004G016082E0AtanP3 q11EdgeS004G016082E0AtanP4 q11EdgeS004G016082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16b34bd09381fc2c : q11EdgeS004G016082E0AtanP5 = N3.frac (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanP5_exact : (q11EdgeS004G016082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G016082E0AtanP5 = N3.frac (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16b34bd09381fc2c
  have hBridge2 : q11EdgeS004G016082E0AtanP4 = N3.frac (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ab0bfd139320576
  have hBridge3 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge10 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8343822589056229813555490673699011023485736072449475793749879578071141976770550886906561 : Int) * (9557433069069209256241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0AtanP4 * (q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E0AtanP4 * (q11EdgeS004G016082E0AtanDown ^ 2)) = q11EdgeS004G016082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0AtanDown ^ 2) 4 q11EdgeS004G016082E0AtanP4 q11EdgeS004G016082E0AtanP5 q11EdgeS004G016082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c4b3497364312cd : q11EdgeS004G016082E0AtanP6 = N3.frac (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanP6_exact : (q11EdgeS004G016082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G016082E0AtanP6 = N3.frac (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9c4b3497364312cd
  have hBridge2 : q11EdgeS004G016082E0AtanP5 = N3.frac (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16b34bd09381fc2c
  have hBridge3 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97762124921 : Int) * (97762124921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9557433069069209256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082E0AtanDown ^ 2) = (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanDown) := pow_two q11EdgeS004G016082E0AtanDown
  have hBridge10 : (q11EdgeS004G016082E0AtanDown ^ 2) = N3.frac (9557433069069209256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79745525935092678076134387682855762117766630161867507759746775304960661845362511501465849540460354992073097201 : Int) * (9557433069069209256241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082E0AtanP5 * (q11EdgeS004G016082E0AtanDown ^ 2)) = N3.frac (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082E0AtanP5 * (q11EdgeS004G016082E0AtanDown ^ 2)) = q11EdgeS004G016082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082E0AtanDown ^ 2) 5 q11EdgeS004G016082E0AtanP5 q11EdgeS004G016082E0AtanP6 q11EdgeS004G016082E0AtanP5_exact hBridge19
def q11EdgeS004G016082E0AtanSeries : QI := ⟨((13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199 : Rat) / (45045 * 2 ^ 520)), ((13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G016082E0AtanShifted : QI := ⟨((4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082E0AtanPositive : QI := ⟨((18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082E0AtanValue : QI := ⟨((1360246224185 : Rat) / 1099511627776), ((1360246224187 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0918721bdaa0e5cc : q11EdgeS004G016082E0AtanSeries.lo = N3.frac (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4b2a51fd902d7aa : q11EdgeS004G016082E0AtanSeries.hi = N3.frac (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanSeries_exact : atser q11EdgeS004G016082E0AtanRatio = q11EdgeS004G016082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082E0AtanRatio q11EdgeS004G016082E0AtanDown q11EdgeS004G016082E0AtanUp q11EdgeS004G016082E0AtanH0 q11EdgeS004G016082E0AtanP6 q11EdgeS004G016082E0AtanSeries
    q11EdgeS004G016082E0AtanDown_exact q11EdgeS004G016082E0AtanUp_exact q11EdgeS004G016082E0AtanH0_exact q11EdgeS004G016082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E0AtanDown = N3.frac (97762124921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082E0AtanUp = N3.frac (48881062461) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082E0AtanH0 = N3.frac (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7133a6e8b7714767
  have hBridge7 : q11EdgeS004G016082E0AtanP6 = N3.frac (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9c4b3497364312cd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97762124921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97762124921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G016082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (97762124921 : Int) * (8924028235505693392949802608026731628190993057433132469254471483469115352487310456372808530221240577285126570124338827711093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (872431963158038805088282943248200934742549588527821624063596832904739841535223392903228028079103325084142698783791878977222570363448653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanH0) = N3.frac (872431963158038805088282943248200934742549588527821624063596832904739841535223392903228028079103325084142698783791878977222570363448653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97762124921 : Int) * (762162526682371037563133236819246052965434662216777192985129705017379959702348705081083198348214509912675124859836950376986508881441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (74510628143626953062719414922090209327043005942700010722635975117296980096542960083239443070912367775387738357836652558446633124799111020491161 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanP6) = N3.frac (74510628143626953062719414922090209327043005942700010722635975117296980096542960083239443070912367775387738357836652558446633124799111020491161) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74510628143626953062719414922090209327043005942700010722635975117296980096542960083239443070912367775387738357836652558446633124799111020491161 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (74510628143626953062719414922090209327043005942700010722635975117296980096542960083239443070912367775387738357836652558446633124799111020491161 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanP6) / (13 : Rat)) = N3.frac (74510628143626953062719414922090209327043005942700010722635975117296980096542960083239443070912367775387738357836652558446633124799111020491161) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((872431963158038805088282943248200934742549588527821624063596832904739841535223392903228028079103325084142698783791878977222570363448653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (74510628143626953062719414922090209327043005942700010722635975117296980096542960083239443070912367775387738357836652558446633124799111020491161 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanH0) - ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanP6) / (13 : Rat))) = N3.frac (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((872431963158038805088282943248200934742549588527821624063596832904739841535223392903228028079103325084142698783791878977222570363448653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (74510628143626953062719414922090209327043005942700010722635975117296980096542960083239443070912367775387738357836652558446633124799111020491161 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13711171839545074522243743756707010380021736015638820193123956804099357943418364228304749538897756671492451150956015137249570421946316527134322785958843395624929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanH0) + ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanP6) / (13 : Rat))) = N3.frac (13711171839545074522243743756707010380021736015638820193123956804099357943418364228304749538897756671492451150956015137249570421946316527134322785958843395624929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48881062461 : Int) * 1099511627776 - (97762124921 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G016082E0AtanUp - q11EdgeS004G016082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13711171839545074522243743756707010380021736015638820193123956804099357943418364228304749538897756671492451150956015137249570421946316527134322785958843395624929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanH0) + ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G016082E0AtanUp - q11EdgeS004G016082E0AtanDown)) = N3.frac (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G016082E0AtanSeries.lo = N3.frac (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0918721bdaa0e5cc
  have hBridge52 : q11EdgeS004G016082E0AtanSeries.hi = N3.frac (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4b2a51fd902d7aa
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanH0) - ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanP6) / (13 : Rat))) = q11EdgeS004G016082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanH0) + ((q11EdgeS004G016082E0AtanDown * q11EdgeS004G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G016082E0AtanUp - q11EdgeS004G016082E0AtanDown)) = q11EdgeS004G016082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e12b22fda2264242 : q11EdgeS004G016082E0AtanShifted.lo = N3.frac (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d95a4cd61f0a7ab6 : q11EdgeS004G016082E0AtanShifted.hi = N3.frac (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanShifted_exact : atanS q11EdgeS004G016082E0AtanReduced = q11EdgeS004G016082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082E0AtanReduced q11EdgeS004G016082E0AtanRatio q11EdgeS004G016082E0AtanIndex q11EdgeS004G016082E0AtanSeries q11EdgeS004G016082E0AtanShifted
    q11EdgeS004G016082E0AtanIndex_exact q11EdgeS004G016082E0AtanRatio_exact q11EdgeS004G016082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082E0AtanSeries.lo = N3.frac (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0918721bdaa0e5cc
  have hBridge9 : q11EdgeS004G016082E0AtanSeries.hi = N3.frac (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4b2a51fd902d7aa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13711171839544558163590708421922285734476325930488183785092773893025050076110801360232680496184379822151969728247331700222750613944086491966767928119471391879199 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G016082E0AtanSeries.lo) = N3.frac (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13711171839685693685692727626769594427237769191881265796460300429589808668664689098279885881256075859904946146796909541361934183274641981198796326770465236602849 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G016082E0AtanSeries.hi) = N3.frac (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082E0AtanShifted.lo = N3.frac (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12b22fda2264242
  have hBridge21 : q11EdgeS004G016082E0AtanShifted.hi = N3.frac (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95a4cd61f0a7ab6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G016082E0AtanSeries.lo) = q11EdgeS004G016082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G016082E0AtanSeries.hi) = q11EdgeS004G016082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0837bd15910333a2 : q11EdgeS004G016082E0AtanPositive.lo = N3.frac (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbc31eb8c1ef3c27 : q11EdgeS004G016082E0AtanPositive.hi = N3.frac (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082E0AtanPositive_exact : atanP q11EdgeS004G016082E0AtanMagnitude = q11EdgeS004G016082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082E0AtanMagnitude q11EdgeS004G016082E0AtanReduced q11EdgeS004G016082E0AtanShifted q11EdgeS004G016082E0AtanPositive
    q11EdgeS004G016082E0AtanReduced_exact q11EdgeS004G016082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E0AtanMagnitude = N3.frac (11381132437436441) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (1 : Int) * 3944916357421875 < (11381132437436441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7436216080014565 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082E0AtanShifted.lo = N3.frac (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12b22fda2264242
  have hBridge24 : q11EdgeS004G016082E0AtanShifted.hi = N3.frac (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95a4cd61f0a7ab6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4919806689546587889263299732042855133946152960359704609763669729742369690752286340076173806498730447239926816442373617051138870764141577605172136289158865001970876580096598033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082E0AtanShifted.hi) = N3.frac (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4919806689533128156977681520730762161441269863389365467074973035400737440469992892146198470636776382430047788354455043522073177702581448012056276437279642042053102655805628399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082E0AtanShifted.lo) = N3.frac (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082E0AtanPositive.lo = N3.frac (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0837bd15910333a2
  have hBridge46 : q11EdgeS004G016082E0AtanPositive.hi = N3.frac (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbc31eb8c1ef3c27
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082E0AtanShifted.hi) = q11EdgeS004G016082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082E0AtanShifted.lo) = q11EdgeS004G016082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082E0AtanValue_exact : atanI q11EdgeS004G016082E0AtanArgument = q11EdgeS004G016082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082E0AtanArgument q11EdgeS004G016082E0AtanMagnitude q11EdgeS004G016082E0AtanPositive q11EdgeS004G016082E0AtanValue
    q11EdgeS004G016082E0AtanMagnitude_exact q11EdgeS004G016082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E0AtanArgument = N3.frac (11381132437436441) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (0 : Int) * 3944916357421875 ≤ (11381132437436441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11381132437436441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082E0AtanPositive.lo = N3.frac (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0837bd15910333a2
  have hBridge10 : q11EdgeS004G016082E0AtanPositive.hi = N3.frac (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbc31eb8c1ef3c27
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1360246224185 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11349758848606703581690897044694996235353520360136598018227249937991457997053890426728155970588814664859298030801250446940809629602740903910626707240102723272957197164899991552 rfl
  have hInt13 : (18241566288913909040709668895822543322983279853572221948124112596930247463432415312532432141201156904246750009555479477359090344695590517801931635689456079141514043152049414127 : Int) * 1099511627776 < ((1360246224185 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3395229144661467471783515944664924145806343736264387326000236029597576688850966105743534160293220611026871037851343892920209502508199849098091645286241468727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G016082E0AtanPositive.lo) = N3.frac (1360246224185) 1099511627776 := root129_rdn_cert (1360246224185 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1360246224187 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11403903091189221752524677433109784744125322165267046983082102018274141662455802619904756114365144609785210046962896101428137048850094318191415335723538368413317128443444330495 rfl
  have hInt17 : (18241566288927368773069012047100977150755535015489360692718608611753884640435846190300352650492635251718987488297808227267586883100413619094352591201890005866475408838972104721 : Int) * 1099511627776 ≤ (1360246224187 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3341084902078949300949735556250135637034541931133938361145383949314893023449053912566934016516890666100959021689698238432882083260846434817303016802805823586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G016082E0AtanPositive.hi) = N3.frac (1360246224187) 1099511627776 := root129_rup_cert (1360246224187 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082E0AtanValue.lo = N3.frac (1360246224185) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082E0AtanValue.hi = N3.frac (1360246224187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1360246224185 : Int) * 1099511627776 = (1360246224185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082E0AtanPositive.lo) = q11EdgeS004G016082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1360246224187 : Int) * 1099511627776 = (1360246224187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082E0AtanPositive.hi) = q11EdgeS004G016082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082E0 : EV := ⟨⟨((540457954335 : Rat) / 1099511627776), ((540457954341 : Rat) / 1099511627776)⟩, ⟨((1768029353761 : Rat) / 2199023255552), ((442007338441 : Rat) / 549755813888)⟩, ⟨((1360246224185 : Rat) / 1099511627776), ((1360246224187 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082E0AtU_exact : edge q11EdgeS004G016082E0U q11EdgeS004G016082Y = q11EdgeS004G016082E0 := by
  refine q11Edge082_exact q11EdgeS004G016082E0U q11EdgeS004G016082Y q11EdgeS004G016082E0LogArgument q11EdgeS004G016082E0AtanArgument q11EdgeS004G016082E0LogValue q11EdgeS004G016082E0AtanValue q11EdgeS004G016082E0
    q11EdgeS004G016082E0LogArgument_exact q11EdgeS004G016082E0AtanArgument_exact q11EdgeS004G016082E0LogValue_exact q11EdgeS004G016082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082E0U = N3.frac (11381132437436441) (5390721366076250) := rfl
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
  have hInt18 : (0 : Int) * 5390721366076250 ≤ (11381132437436441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11381132437436441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082E0LogValue.lo = N3.frac (1768029353761) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082E0LogValue.hi = N3.frac (442007338441) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1768029353761 : Int) * (2199023255552 : Int) = (1768029353761 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.lo) = N3.frac (1768029353761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (442007338441 : Int) * (549755813888 : Int) = (442007338441 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.hi) = N3.frac (442007338441) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082E0AtanValue.lo = N3.frac (1360246224185) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082E0AtanValue.hi = N3.frac (1360246224187) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1768029353761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-430993901791 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.lo) - (1 : Rat)) = N3.frac (-430993901791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11381132437436441 : Int) * (-430993901791 : Int) * (11854321648202720047267840000 : Int) = (-4905198676010845904158565831 : Int) * 5390721366076250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4905198676010845904158565831) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1360246224185 : Int) * (9483457318562176037814272 : Int) = (8585692127853998991796875 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.lo) = N3.frac (8585692127853998991796875) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4905198676010845904158565831 : Int) * 9483457318562176037814272 + (8585692127853998991796875 : Int) * 11854321648202720047267840000) * (11854321648202720047267840000 : Int) = (5826916483806652835587527919 : Int) * 11854321648202720047267840000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.lo)) = N3.frac (5826916483806652835587527919) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((442007338441 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-107748475447 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.hi) - (1 : Rat)) = N3.frac (-107748475447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11381132437436441 : Int) * (-107748475447 : Int) * (2963580412050680011816960000 : Int) = (-1226299668994175626711564127 : Int) * 5390721366076250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1226299668994175626711564127) (2963580412050680011816960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1360246224187 : Int) * (9483457318562176037814272 : Int) = (8585692127866622724140625 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.hi) = N3.frac (8585692127866622724140625) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1226299668994175626711564127 : Int) * 9483457318562176037814272 + (8585692127866622724140625 : Int) * 2963580412050680011816960000) * (5927160824101360023633920000 : Int) = (2913458241928287949164762371 : Int) * 2963580412050680011816960000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.hi)) = N3.frac (2913458241928287949164762371) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11854321648202720047267840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (540457954335 : Int) * 11854321648202720047267840000 ≤ (5826916483806652835587527919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8311597985897611309449478144 rfl
  have hInt80 : (5826916483806652835587527919 : Int) * 1099511627776 < ((540457954335 : Int)+1) * 11854321648202720047267840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3542723662305108737818361855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.lo))) = N3.frac (540457954335) 1099511627776 := root129_rdn_cert (540457954335 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((540457954341 : Int)-1) * 5927160824101360023633920000 < (2913458241928287949164762371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965488861950157923230416895 rfl
  have hInt84 : (2913458241928287949164762371 : Int) * 1099511627776 ≤ (540457954341 : Int) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3961671962151202100403503104 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.hi))) = N3.frac (540457954341) 1099511627776 := root129_rup_cert (540457954341 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082E0.g.lo = N3.frac (540457954335) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (540457954335 : Int) * 1099511627776 = (540457954335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.lo))) = q11EdgeS004G016082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082E0.g.hi = N3.frac (540457954341) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (540457954341 : Int) * 1099511627776 = (540457954341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082E0AtanValue.hi))) = q11EdgeS004G016082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082E0.l.lo = N3.frac (1768029353761) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1768029353761 : Int) * 2199023255552 = (1768029353761 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.lo) = q11EdgeS004G016082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082E0.l.hi = N3.frac (442007338441) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (442007338441 : Int) * 549755813888 = (442007338441 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082E0LogValue.hi) = q11EdgeS004G016082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082E0.a.lo = N3.frac (1360246224185) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1360246224185 : Int) * 1099511627776 = (1360246224185 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082E0AtanValue.lo = q11EdgeS004G016082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082E0.a.hi = N3.frac (1360246224187) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1360246224187 : Int) * 1099511627776 = (1360246224187 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082E0AtanValue.hi = q11EdgeS004G016082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082E0_exact : edge (q11EdgeS004G016082X) q11EdgeS004G016082Y = q11EdgeS004G016082E0 := by
  rw [q11EdgeS004G016082E0U_exact]
  exact q11EdgeS004G016082E0AtU_exact

end Li2Lean.P0.Q11Data
end
