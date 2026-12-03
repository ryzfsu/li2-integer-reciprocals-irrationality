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
def q11EdgeS004G016082F04U : Rat := ((17819689292389783 : Rat) / 2695360683038125)
def q11EdgeS004G016082F04LogArgument : Rat := ((1285727670976299015292433539663981 : Rat) / 29059876846670990964320814062500)
def q11EdgeS004G016082F04AtanArgument : Rat := ((35639378584779566 : Rat) / 3944916357421875)
theorem q11EdgeS004G016082F04U_exact : q11EdgeS004G016082X + frequencyEdge 4 = q11EdgeS004G016082F04U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 2 + (9 : Int) * 5390721366076250) * (2695360683038125 : Int) = (17819689292389783 : Int) * 5390721366076250 * 2 := rfl
  have hBridge7 : (q11EdgeS004G016082X + frequencyEdge 4) = N3.frac (17819689292389783) (2695360683038125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082F04U = N3.frac (17819689292389783) (2695360683038125) := rfl
  have hInt9 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17819689292389783 : Int) * 2695360683038125 = (17819689292389783 : Int) * 2695360683038125 := rfl
  have hBridge12 : (q11EdgeS004G016082X + frequencyEdge 4) = q11EdgeS004G016082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082F04LogArgument_exact : q11EdgeS004G016082F04U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082F04LogArgument := by
  have hBridge1 : q11EdgeS004G016082F04U = N3.frac (17819689292389783) (2695360683038125) := rfl
  have hInt2 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17819689292389783 : Int) * (17819689292389783 : Int) * (7264969211667747741080203515625 : Int) = (317541326477311085166759202787089 : Int) * 2695360683038125 * 2695360683038125 := rfl
  have hBridge6 : (q11EdgeS004G016082F04U * q11EdgeS004G016082F04U) = N3.frac (317541326477311085166759202787089) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04U ^ 2) = (q11EdgeS004G016082F04U * q11EdgeS004G016082F04U) := pow_two q11EdgeS004G016082F04U
  have hBridge8 : (q11EdgeS004G016082F04U ^ 2) = N3.frac (317541326477311085166759202787089) (7264969211667747741080203515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((317541326477311085166759202787089 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 7264969211667747741080203515625) * (29059876846670990964320814062500 : Int) = (1285727670976299015292433539663981 : Int) * 7264969211667747741080203515625 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082F04U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (1285727670976299015292433539663981) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082F04LogArgument = N3.frac (1285727670976299015292433539663981) (29059876846670990964320814062500) := rfl
  have hInt23 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1285727670976299015292433539663981 : Int) * 29059876846670990964320814062500 = (1285727670976299015292433539663981 : Int) * 29059876846670990964320814062500 := rfl
  have hBridge26 : ((q11EdgeS004G016082F04U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082F04AtanArgument_exact : q11EdgeS004G016082F04U / q11EdgeS004G016082Y = q11EdgeS004G016082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G016082F04U = N3.frac (17819689292389783) (2695360683038125) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17819689292389783 : Int) * 8625154185722 * (3944916357421875 : Int) = (35639378584779566 : Int) * 2695360683038125 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082F04U / q11EdgeS004G016082Y) = N3.frac (35639378584779566) (3944916357421875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082F04AtanArgument = N3.frac (35639378584779566) (3944916357421875) := rfl
  have hInt10 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35639378584779566 : Int) * 3944916357421875 = (35639378584779566 : Int) * 3944916357421875 := rfl
  have hBridge13 : (q11EdgeS004G016082F04U / q11EdgeS004G016082Y) = q11EdgeS004G016082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082F04LogK : Int := 6
def q11EdgeS004G016082F04LogDown : Rat := ((380053799095 : Rat) / 549755813888)
def q11EdgeS004G016082F04LogUp : Rat := ((760107598191 : Rat) / 1099511627776)
def q11EdgeS004G016082F04LogY : Rat := ((-169702014793 : Rat) / 929809612983)
theorem q11EdgeS004G016082F04LogK_exact : logRed q11EdgeS004G016082F04LogArgument = q11EdgeS004G016082F04LogK := by
  have hBridge1 : q11EdgeS004G016082F04LogArgument = N3.frac (1285727670976299015292433539663981) (29059876846670990964320814062500) := rfl
  have hInt2 : (29059876846670990964320814062500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11927008662075911831670983280579 : Int) * 1285727670976299015292433539663981 + (527699589014663115978855563448370 : Int) * 29059876846670990964320814062500 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082F04LogArgument.num = (1285727670976299015292433539663981 : Int) ∧ q11EdgeS004G016082F04LogArgument.den = (29059876846670990964320814062500 : Nat) := N3.canonical hInt2 (-11927008662075911831670983280579) (527699589014663115978855563448370) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1285727670976299015292433539663981 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1285727670976299015292433539663981 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1285727670976299015292433539663981 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 29059876846670990964320814062500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (29059876846670990964320814062500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 29059876846670990964320814062500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1285727670976299015292433539663981 : Int) * 1 * (929916059093471710858266050000000 : Int) = (1285727670976299015292433539663981 : Int) * 29059876846670990964320814062500 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082F04LogArgument / pow2z (5 : Int)) = N3.frac (1285727670976299015292433539663981) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt41 : (4 : Int) * 929916059093471710858266050000000 < (1285727670976299015292433539663981 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137518776555010202444236418991942 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G016082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 104 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G016082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1285727670976299015292433539663981 : Int) - (Nat.log2 29059876846670990964320814062500 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G016082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G016082F04LogDown_exact : rdn (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK) = q11EdgeS004G016082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogArgument = N3.frac (1285727670976299015292433539663981) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1859832118186943421716532100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1285727670976299015292433539663981 : Int) * 1 * (1859832118186943421716532100000000 : Int) = (1285727670976299015292433539663981 : Int) * 29059876846670990964320814062500 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK) = N3.frac (1285727670976299015292433539663981) (1859832118186943421716532100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1859832118186943421716532100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (760107598190 : Int) * 1859832118186943421716532100000000 ≤ (1285727670976299015292433539663981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98099721916016305204310386336256 rfl
  have hInt18 : (1285727670976299015292433539663981 : Int) * 1099511627776 < ((760107598190 : Int)+1) * 1859832118186943421716532100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1761732396270927116512221713663743 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK)) = N3.frac (760107598190) 1099511627776 := root129_rdn_cert (760107598190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F04LogDown = N3.frac (380053799095) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760107598190 : Int) * 549755813888 = (380053799095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK)) = q11EdgeS004G016082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F04LogUp_exact : rup (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK) = q11EdgeS004G016082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogArgument = N3.frac (1285727670976299015292433539663981) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1859832118186943421716532100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1285727670976299015292433539663981 : Int) * 1 * (1859832118186943421716532100000000 : Int) = (1285727670976299015292433539663981 : Int) * 29059876846670990964320814062500 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK) = N3.frac (1285727670976299015292433539663981) (1859832118186943421716532100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1859832118186943421716532100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((760107598191 : Int)-1) * 1859832118186943421716532100000000 < (1285727670976299015292433539663981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98099721916016305204310386336255 rfl
  have hInt18 : (1285727670976299015292433539663981 : Int) * 1099511627776 ≤ (760107598191 : Int) * 1859832118186943421716532100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1761732396270927116512221713663744 rfl
  have hBridge19 : (rup (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK)) = N3.frac (760107598191) 1099511627776 := root129_rup_cert (760107598191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F04LogUp = N3.frac (760107598191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760107598191 : Int) * 1099511627776 = (760107598191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082F04LogArgument / pow2z q11EdgeS004G016082F04LogK)) = q11EdgeS004G016082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F04LogY_exact : logCoordinate q11EdgeS004G016082F04LogDown = q11EdgeS004G016082F04LogY := by
  have hBridge1 : q11EdgeS004G016082F04LogDown = N3.frac (380053799095) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((380053799095 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-169702014793 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082F04LogDown - (1 : Rat)) = N3.frac (-169702014793) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((380053799095 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (929809612983 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082F04LogDown + (1 : Rat)) = N3.frac (929809612983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-169702014793 : Int) * 549755813888 * (929809612983 : Int) = (-169702014793 : Int) * 549755813888 * (929809612983 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082F04LogDown - (1 : Rat)) / (q11EdgeS004G016082F04LogDown + (1 : Rat))) = N3.frac (-169702014793) (929809612983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082F04LogDown = ((q11EdgeS004G016082F04LogDown - (1 : Rat)) / (q11EdgeS004G016082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082F04LogDown = N3.frac (-169702014793) (929809612983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt23 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-169702014793 : Int) * 929809612983 = (-169702014793 : Int) * 929809612983 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082F04LogDown = q11EdgeS004G016082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082F04LogH0 : Rat := ((62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876 : Rat) / 61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955)
def q11EdgeS004G016082F04LogH1 : Rat := ((24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729 : Rat) / 71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595)
def q11EdgeS004G016082F04LogH2 : Rat := ((16990828777831133695275821778956881335993251807063838194605335954708232736 : Rat) / 82928472531993354341803194370253407892580994713246299759550591801376751355)
def q11EdgeS004G016082F04LogH3 : Rat := ((2813552228973942185993927212533752487858501460957 : Rat) / 19184284133278399705885390660333662532206572793039)
def q11EdgeS004G016082F04LogH4 : Rat := ((361822001658325591897660 : Rat) / 3170001693450519554580393)
def q11EdgeS004G016082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F04LogP1 : Rat := ((28798773824803590832849 : Rat) / 864545916395596242158289)
def q11EdgeS004G016082F04LogP2 : Rat := ((829369373812192444261162039315790949457456801 : Rat) / 747439641556301287242287947805207631124931407521)
def q11EdgeS004G016082F04LogP3 : Rat := ((23884821013636312481680125694064551478729833653441271199409029256049 : Rat) / 646195889859688475390674241846130451111020738025295842282212403647091569)
def q11EdgeS004G016082F04LogP4 : Rat := ((687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601 : Rat) / 558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441)
def q11EdgeS004G016082F04LogP5 : Rat := ((19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249 : Rat) / 482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449)
def q11EdgeS004G016082F04LogP6 : Rat := ((570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401 : Rat) / 417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761)
theorem q11EdgeS004G016082F04LogH6_exact : hsum (q11EdgeS004G016082F04LogY ^ 2) 6 0 = q11EdgeS004G016082F04LogH6 := by
  have hBridge1 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt2 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge6 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge8 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082F04LogH5_exact : hsum (q11EdgeS004G016082F04LogY ^ 2) 5 1 = q11EdgeS004G016082F04LogH5 := by
  have hBridge1 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt2 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge6 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge8 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28798773824803590832849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 864545916395596242158289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH6)) = q11EdgeS004G016082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 5 0 q11EdgeS004G016082F04LogH6 q11EdgeS004G016082F04LogH5 q11EdgeS004G016082F04LogH6_exact hBridge32
theorem q11EdgeS004G016082F04LogH4_exact : hsum (q11EdgeS004G016082F04LogY ^ 2) 4 2 = q11EdgeS004G016082F04LogH4 := by
  have hBridge1 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt2 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge6 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge8 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogH4 = N3.frac (361822001658325591897660) (3170001693450519554580393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9510005080351558663741179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28798773824803590832849 : Int) * (1 : Int) * (9510005080351558663741179 : Int) = (28798773824803590832849 : Int) * 864545916395596242158289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH5) = N3.frac (28798773824803590832849) (9510005080351558663741179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9510005080351558663741179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3170001693450519554580393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9510005080351558663741179 + (28798773824803590832849 : Int) * 9) * (3170001693450519554580393 : Int) = (361822001658325591897660 : Int) * 9 * 9510005080351558663741179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH5)) = N3.frac (361822001658325591897660) (3170001693450519554580393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3170001693450519554580393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3170001693450519554580393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361822001658325591897660 : Int) * 3170001693450519554580393 = (361822001658325591897660 : Int) * 3170001693450519554580393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH5)) = q11EdgeS004G016082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 4 1 q11EdgeS004G016082F04LogH5 q11EdgeS004G016082F04LogH4 q11EdgeS004G016082F04LogH5_exact hBridge32
theorem q11EdgeS004G016082F04LogH3_exact : hsum (q11EdgeS004G016082F04LogY ^ 2) 3 3 = q11EdgeS004G016082F04LogH3 := by
  have hBridge1 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt2 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge6 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge8 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogH3 = N3.frac (2813552228973942185993927212533752487858501460957) (19184284133278399705885390660333662532206572793039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F04LogH4 = N3.frac (361822001658325591897660) (3170001693450519554580393) := rfl
  have hInt19 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3170001693450519554580393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2740612019039771386555055808619094647458081827577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28798773824803590832849 : Int) * (361822001658325591897660 : Int) * (2740612019039771386555055808619094647458081827577 : Int) = (10420029990595828491267343416379691485774233340 : Int) * 864545916395596242158289 * 3170001693450519554580393 := rfl
  have hBridge23 : ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH4) = N3.frac (10420029990595828491267343416379691485774233340) (2740612019039771386555055808619094647458081827577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2740612019039771386555055808619094647458081827577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19184284133278399705885390660333662532206572793039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2740612019039771386555055808619094647458081827577 + (10420029990595828491267343416379691485774233340 : Int) * 7) * (19184284133278399705885390660333662532206572793039 : Int) = (2813552228973942185993927212533752487858501460957 : Int) * 7 * 2740612019039771386555055808619094647458081827577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH4)) = N3.frac (2813552228973942185993927212533752487858501460957) (19184284133278399705885390660333662532206572793039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19184284133278399705885390660333662532206572793039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19184284133278399705885390660333662532206572793039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2813552228973942185993927212533752487858501460957 : Int) * 19184284133278399705885390660333662532206572793039 = (2813552228973942185993927212533752487858501460957 : Int) * 19184284133278399705885390660333662532206572793039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH4)) = q11EdgeS004G016082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 3 2 q11EdgeS004G016082F04LogH4 q11EdgeS004G016082F04LogH3 q11EdgeS004G016082F04LogH4_exact hBridge32
theorem q11EdgeS004G016082F04LogH2_exact : hsum (q11EdgeS004G016082F04LogY ^ 2) 2 4 = q11EdgeS004G016082F04LogH2 := by
  have hBridge1 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt2 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge6 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge8 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogH2 = N3.frac (16990828777831133695275821778956881335993251807063838194605335954708232736) (82928472531993354341803194370253407892580994713246299759550591801376751355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F04LogH3 = N3.frac (2813552228973942185993927212533752487858501460957) (19184284133278399705885390660333662532206572793039) := rfl
  have hInt19 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19184284133278399705885390660333662532206572793039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16585694506398670868360638874050681578516198942649259951910118360275350271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28798773824803590832849 : Int) * (2813552228973942185993927212533752487858501460957 : Int) * (16585694506398670868360638874050681578516198942649259951910118360275350271 : Int) = (81026854286492565383036580981239951495410572882915648539043518886576493 : Int) * 864545916395596242158289 * 19184284133278399705885390660333662532206572793039 := rfl
  have hBridge23 : ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH3) = N3.frac (81026854286492565383036580981239951495410572882915648539043518886576493) (16585694506398670868360638874050681578516198942649259951910118360275350271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16585694506398670868360638874050681578516198942649259951910118360275350271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82928472531993354341803194370253407892580994713246299759550591801376751355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16585694506398670868360638874050681578516198942649259951910118360275350271 + (81026854286492565383036580981239951495410572882915648539043518886576493 : Int) * 5) * (82928472531993354341803194370253407892580994713246299759550591801376751355 : Int) = (16990828777831133695275821778956881335993251807063838194605335954708232736 : Int) * 5 * 16585694506398670868360638874050681578516198942649259951910118360275350271 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH3)) = N3.frac (16990828777831133695275821778956881335993251807063838194605335954708232736) (82928472531993354341803194370253407892580994713246299759550591801376751355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82928472531993354341803194370253407892580994713246299759550591801376751355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82928472531993354341803194370253407892580994713246299759550591801376751355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16990828777831133695275821778956881335993251807063838194605335954708232736 : Int) * 82928472531993354341803194370253407892580994713246299759550591801376751355 = (16990828777831133695275821778956881335993251807063838194605335954708232736 : Int) * 82928472531993354341803194370253407892580994713246299759550591801376751355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH3)) = q11EdgeS004G016082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 2 3 q11EdgeS004G016082F04LogH3 q11EdgeS004G016082F04LogH2 q11EdgeS004G016082F04LogH3_exact hBridge32
theorem q11EdgeS004G016082F04LogH1_exact : hsum (q11EdgeS004G016082F04LogY ^ 2) 1 5 = q11EdgeS004G016082F04LogH1 := by
  have hBridge1 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt2 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge6 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge8 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogH1 = N3.frac (24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729) (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F04LogH2 = N3.frac (16990828777831133695275821778956881335993251807063838194605335954708232736) (82928472531993354341803194370253407892580994713246299759550591801376751355) := rfl
  have hInt19 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82928472531993354341803194370253407892580994713246299759550591801376751355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28798773824803590832849 : Int) * (16990828777831133695275821778956881335993251807063838194605335954708232736 : Int) * (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) = (489315035068722838804125806221981112843801462237161242716053771099290980933520135751119165944864 : Int) * 864545916395596242158289 * 82928472531993354341803194370253407892580994713246299759550591801376751355 := rfl
  have hBridge23 : ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH2) = N3.frac (489315035068722838804125806221981112843801462237161242716053771099290980933520135751119165944864) (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 + (489315035068722838804125806221981112843801462237161242716053771099290980933520135751119165944864 : Int) * 3) * (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) = (24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729 : Int) * 3 * 71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH2)) = N3.frac (24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729) (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729 : Int) * 71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 = (24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729 : Int) * 71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH2)) = q11EdgeS004G016082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 1 4 q11EdgeS004G016082F04LogH2 q11EdgeS004G016082F04LogH1 q11EdgeS004G016082F04LogH2_exact hBridge32
theorem q11EdgeS004G016082F04LogH0_exact : hsum (q11EdgeS004G016082F04LogY ^ 2) 0 6 = q11EdgeS004G016082F04LogH0 := by
  have hBridge1 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt2 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge6 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge8 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F04LogH0 = N3.frac (62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876) (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F04LogH1 = N3.frac (24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729) (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595) := rfl
  have hInt19 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28798773824803590832849 : Int) * (24387805795221798151114219307477047426340653549645795386156754776003329257417811158369296667688729 : Int) * (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) = (702338903179826842038861728947298644753127698106876574404857954287264410091092991616585966978645183850928042125000258921 : Int) * 864545916395596242158289 * 71695472280459225936930280503765198940490556262225902430322103014712114829452873067854532505231595 := rfl
  have hBridge23 : ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH1) = N3.frac (702338903179826842038861728947298644753127698106876574404857954287264410091092991616585966978645183850928042125000258921) (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 + (702338903179826842038861728947298644753127698106876574404857954287264410091092991616585966978645183850928042125000258921 : Int) * 1) * (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) = (62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876 : Int) * 1 * 61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH1)) = N3.frac (62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876) (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876 : Int) * 61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 = (62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876 : Int) * 61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F04LogY ^ 2) * q11EdgeS004G016082F04LogH1)) = q11EdgeS004G016082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 0 5 q11EdgeS004G016082F04LogH1 q11EdgeS004G016082F04LogH0 q11EdgeS004G016082F04LogH1_exact hBridge32
theorem q11EdgeS004G016082F04LogP0_exact : (q11EdgeS004G016082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F04LogP0 := by
  have hBridge1 : q11EdgeS004G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082F04LogP1_exact : (q11EdgeS004G016082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F04LogP1 := by
  have hBridge1 : q11EdgeS004G016082F04LogP1 = N3.frac (28798773824803590832849) (864545916395596242158289) := rfl
  have hBridge2 : q11EdgeS004G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt4 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge8 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge10 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28798773824803590832849 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 1 * 864545916395596242158289 := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogP0 * (q11EdgeS004G016082F04LogY ^ 2)) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28798773824803590832849 : Int) * 864545916395596242158289 = (28798773824803590832849 : Int) * 864545916395596242158289 := rfl
  have hBridge19 : (q11EdgeS004G016082F04LogP0 * (q11EdgeS004G016082F04LogY ^ 2)) = q11EdgeS004G016082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 0 q11EdgeS004G016082F04LogP0 q11EdgeS004G016082F04LogP1 q11EdgeS004G016082F04LogP0_exact hBridge19
theorem q11EdgeS004G016082F04LogP2_exact : (q11EdgeS004G016082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F04LogP2 := by
  have hBridge1 : q11EdgeS004G016082F04LogP2 = N3.frac (829369373812192444261162039315790949457456801) (747439641556301287242287947805207631124931407521) := rfl
  have hBridge2 : q11EdgeS004G016082F04LogP1 = N3.frac (28798773824803590832849) (864545916395596242158289) := rfl
  have hBridge3 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt4 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge8 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge10 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge9.trans hBridge8
  have hInt11 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (747439641556301287242287947805207631124931407521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28798773824803590832849 : Int) * (28798773824803590832849 : Int) * (747439641556301287242287947805207631124931407521 : Int) = (829369373812192444261162039315790949457456801 : Int) * 864545916395596242158289 * 864545916395596242158289 := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogP1 * (q11EdgeS004G016082F04LogY ^ 2)) = N3.frac (829369373812192444261162039315790949457456801) (747439641556301287242287947805207631124931407521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (747439641556301287242287947805207631124931407521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (747439641556301287242287947805207631124931407521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (829369373812192444261162039315790949457456801 : Int) * 747439641556301287242287947805207631124931407521 = (829369373812192444261162039315790949457456801 : Int) * 747439641556301287242287947805207631124931407521 := rfl
  have hBridge19 : (q11EdgeS004G016082F04LogP1 * (q11EdgeS004G016082F04LogY ^ 2)) = q11EdgeS004G016082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 1 q11EdgeS004G016082F04LogP1 q11EdgeS004G016082F04LogP2 q11EdgeS004G016082F04LogP1_exact hBridge19
theorem q11EdgeS004G016082F04LogP3_exact : (q11EdgeS004G016082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F04LogP3 := by
  have hBridge1 : q11EdgeS004G016082F04LogP3 = N3.frac (23884821013636312481680125694064551478729833653441271199409029256049) (646195889859688475390674241846130451111020738025295842282212403647091569) := rfl
  have hBridge2 : q11EdgeS004G016082F04LogP2 = N3.frac (829369373812192444261162039315790949457456801) (747439641556301287242287947805207631124931407521) := rfl
  have hBridge3 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt4 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge8 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge10 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge9.trans hBridge8
  have hInt11 : (747439641556301287242287947805207631124931407521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646195889859688475390674241846130451111020738025295842282212403647091569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (829369373812192444261162039315790949457456801 : Int) * (28798773824803590832849 : Int) * (646195889859688475390674241846130451111020738025295842282212403647091569 : Int) = (23884821013636312481680125694064551478729833653441271199409029256049 : Int) * 747439641556301287242287947805207631124931407521 * 864545916395596242158289 := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogP2 * (q11EdgeS004G016082F04LogY ^ 2)) = N3.frac (23884821013636312481680125694064551478729833653441271199409029256049) (646195889859688475390674241846130451111020738025295842282212403647091569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646195889859688475390674241846130451111020738025295842282212403647091569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646195889859688475390674241846130451111020738025295842282212403647091569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23884821013636312481680125694064551478729833653441271199409029256049 : Int) * 646195889859688475390674241846130451111020738025295842282212403647091569 = (23884821013636312481680125694064551478729833653441271199409029256049 : Int) * 646195889859688475390674241846130451111020738025295842282212403647091569 := rfl
  have hBridge19 : (q11EdgeS004G016082F04LogP2 * (q11EdgeS004G016082F04LogY ^ 2)) = q11EdgeS004G016082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 2 q11EdgeS004G016082F04LogP2 q11EdgeS004G016082F04LogP3 q11EdgeS004G016082F04LogP2_exact hBridge19
theorem q11EdgeS004G016082F04LogP4_exact : (q11EdgeS004G016082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F04LogP4 := by
  have hBridge1 : q11EdgeS004G016082F04LogP4 = N3.frac (687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601) (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441) := rfl
  have hBridge2 : q11EdgeS004G016082F04LogP3 = N3.frac (23884821013636312481680125694064551478729833653441271199409029256049) (646195889859688475390674241846130451111020738025295842282212403647091569) := rfl
  have hBridge3 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt4 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge8 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge10 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge9.trans hBridge8
  have hInt11 : (646195889859688475390674241846130451111020738025295842282212403647091569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23884821013636312481680125694064551478729833653441271199409029256049 : Int) * (28798773824803590832849 : Int) * (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 : Int) = (687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601 : Int) * 646195889859688475390674241846130451111020738025295842282212403647091569 * 864545916395596242158289 := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogP3 * (q11EdgeS004G016082F04LogY ^ 2)) = N3.frac (687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601) (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601 : Int) * 558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 = (687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601 : Int) * 558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 := rfl
  have hBridge19 : (q11EdgeS004G016082F04LogP3 * (q11EdgeS004G016082F04LogY ^ 2)) = q11EdgeS004G016082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 3 q11EdgeS004G016082F04LogP3 q11EdgeS004G016082F04LogP4 q11EdgeS004G016082F04LogP3_exact hBridge19
theorem q11EdgeS004G016082F04LogP5_exact : (q11EdgeS004G016082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F04LogP5 := by
  have hBridge1 : q11EdgeS004G016082F04LogP5 = N3.frac (19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249) (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449) := rfl
  have hBridge2 : q11EdgeS004G016082F04LogP4 = N3.frac (687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601) (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441) := rfl
  have hBridge3 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt4 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge8 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge10 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge9.trans hBridge8
  have hInt11 : (558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (687853558217628206164091384112398583553249563285358910073057935566396513837855022781153601 : Int) * (28798773824803590832849 : Int) * (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 : Int) = (19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249 : Int) * 558666017769812150157898289639728822912913425419942096859652750763990505164567842087178175365441 * 864545916395596242158289 := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogP4 * (q11EdgeS004G016082F04LogY ^ 2)) = N3.frac (19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249) (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249 : Int) * 482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 = (19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249 : Int) * 482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 := rfl
  have hBridge19 : (q11EdgeS004G016082F04LogP4 * (q11EdgeS004G016082F04LogY ^ 2)) = q11EdgeS004G016082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 4 q11EdgeS004G016082F04LogP4 q11EdgeS004G016082F04LogP5 q11EdgeS004G016082F04LogP4_exact hBridge19
theorem q11EdgeS004G016082F04LogP6_exact : (q11EdgeS004G016082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F04LogP6 := by
  have hBridge1 : q11EdgeS004G016082F04LogP6 = N3.frac (570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401) (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761) := rfl
  have hBridge2 : q11EdgeS004G016082F04LogP5 = N3.frac (19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249) (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449) := rfl
  have hBridge3 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hInt4 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge8 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge10 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge9.trans hBridge8
  have hInt11 : (482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19809339047695844092768762359704909872804227977666429352157977901618510058596502163469542076102565314488585439249 : Int) * (28798773824803590832849 : Int) * (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 : Int) = (570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401 : Int) * 482992424291880699757463314386582730632894344220596604814027729422749715299818882813868730432255225804078782473142290449 * 864545916395596242158289 := rfl
  have hBridge15 : (q11EdgeS004G016082F04LogP5 * (q11EdgeS004G016082F04LogY ^ 2)) = N3.frac (570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401) (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401 : Int) * 417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 = (570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401 : Int) * 417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 := rfl
  have hBridge19 : (q11EdgeS004G016082F04LogP5 * (q11EdgeS004G016082F04LogY ^ 2)) = q11EdgeS004G016082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04LogY ^ 2) 5 q11EdgeS004G016082F04LogP5 q11EdgeS004G016082F04LogP6 q11EdgeS004G016082F04LogP5_exact hBridge19
def q11EdgeS004G016082F04LogPositive : QI := ⟨((4166843072169 : Rat) / 1099511627776), ((4166843073305 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082F04LogPositive_exact : logPos q11EdgeS004G016082F04LogArgument q11EdgeS004G016082F04LogK = q11EdgeS004G016082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082F04LogArgument q11EdgeS004G016082F04LogK q11EdgeS004G016082F04LogDown q11EdgeS004G016082F04LogUp q11EdgeS004G016082F04LogY q11EdgeS004G016082F04LogH0 q11EdgeS004G016082F04LogP6 q11EdgeS004G016082F04LogPositive
    q11EdgeS004G016082F04LogDown_exact q11EdgeS004G016082F04LogUp_exact q11EdgeS004G016082F04LogY_exact q11EdgeS004G016082F04LogH0_exact q11EdgeS004G016082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F04LogDown = N3.frac (380053799095) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082F04LogUp = N3.frac (760107598191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082F04LogY = N3.frac (-169702014793) (929809612983) := rfl
  have hBridge7 : q11EdgeS004G016082F04LogH0 = N3.frac (62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876) (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955) := rfl
  have hBridge8 : q11EdgeS004G016082F04LogP6 = N3.frac (570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401) (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (380053799095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380053799094 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (929809612983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929809612982 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-169702014793 : Int) * 1 < (0 : Int) * 929809612983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169702014792 rfl
  have hBridge16 : q11EdgeS004G016082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082F04LogY) = N3.frac (169702014793) (929809612983) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-169702014793) (929809612983))
  have hInt18 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-169702014793 : Int) * (62686366687304516644246653741892082409307901873083440858871749896873477873567849619396406372451399162041038459511594199876 : Int) * (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 : Int) = (-10638002726888373488857660351647318972833944644557798489155594326289019166549569399800008373948786808270236112729118490462369950765668 : Int) * 929809612983 * 61984027784124689802207792012944783764554774174976564284466891942586213463476756627779820405472753978190110417386593940955 := rfl
  have hBridge22 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0) = N3.frac (-10638002726888373488857660351647318972833944644557798489155594326289019166549569399800008373948786808270236112729118490462369950765668) (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10638002726888373488857660351647318972833944644557798489155594326289019166549569399800008373948786808270236112729118490462369950765668 : Int) * (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 : Int) = (-21276005453776746977715320703294637945667889289115596978311188652578038333099138799600016747897573616540472225458236980924739901531336 : Int) * 1 * 57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) = N3.frac (-21276005453776746977715320703294637945667889289115596978311188652578038333099138799600016747897573616540472225458236980924739901531336) (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (388259789365860979996787088120159315750316690833800483333323038535531745418964203594580101724733437173465768761345251316517786457073182674344568648763503063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169702014793 : Int) * (570484674853442765635940181018490337372199801202309654446173884840510243686771008566348064328109893578524111295646945397805998403090401 : Int) * (388259789365860979996787088120159315750316690833800483333323038535531745418964203594580101724733437173465768761345251316517786457073182674344568648763503063 : Int) = (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993 : Int) * 929809612983 * 417569128071554638975327002757864447672902674586824075781306261697913798475461382618188682062209056520609797913753788950181138715788112670881761 := rfl
  have hBridge32 : ((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) = N3.frac (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993) (388259789365860979996787088120159315750316690833800483333323038535531745418964203594580101724733437173465768761345251316517786457073182674344568648763503063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (929809612983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-169702014793 : Int) * (-169702014793 : Int) * (864545916395596242158289 : Int) = (28798773824803590832849 : Int) * 929809612983 * 929809612983 := rfl
  have hBridge37 : (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) = N3.frac (28798773824803590832849) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082F04LogY ^ 2) = (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogY) := pow_two q11EdgeS004G016082F04LogY
  have hBridge39 : (q11EdgeS004G016082F04LogY ^ 2) = N3.frac (28798773824803590832849) (864545916395596242158289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 864545916395596242158289 - (28798773824803590832849 : Int) * 1) * (864545916395596242158289 : Int) = (835747142570792651325440 : Int) * 1 * 864545916395596242158289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2)) = N3.frac (835747142570792651325440) (864545916395596242158289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (388259789365860979996787088120159315750316690833800483333323038535531745418964203594580101724733437173465768761345251316517786457073182674344568648763503063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (864545916395596242158289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (375326519255893842400440350688007332240723203559278377771083495956732669797871353099616651157968571438128750983346198653825919984719429068468913365822996480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (835747142570792651325440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993 : Int) * 864545916395596242158289 * (375326519255893842400440350688007332240723203559278377771083495956732669797871353099616651157968571438128750983346198653825919984719429068468913365822996480 : Int) = (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993 : Int) * 388259789365860979996787088120159315750316690833800483333323038535531745418964203594580101724733437173465768761345251316517786457073182674344568648763503063 * (835747142570792651325440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))) = N3.frac (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993) (375326519255893842400440350688007332240723203559278377771083495956732669797871353099616651157968571438128750983346198653825919984719429068468913365822996480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (375326519255893842400440350688007332240723203559278377771083495956732669797871353099616651157968571438128750983346198653825919984719429068468913365822996480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993 : Int) * (187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 : Int) = (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993 : Int) * 1 * 375326519255893842400440350688007332240723203559278377771083495956732669797871353099616651157968571438128750983346198653825919984719429068468913365822996480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2)))) = N3.frac (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993) (187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G016082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G016082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((760107598191 : Int) * 549755813888 - (380053799095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G016082F04LogUp - q11EdgeS004G016082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (760107598190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (380053799095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (760107598190 : Int) = (1 : Int) * 1099511627776 * (380053799095 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082F04LogUp - q11EdgeS004G016082F04LogDown) / q11EdgeS004G016082F04LogDown) = N3.frac (1) (760107598190) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21276005453776746977715320703294637945667889289115596978311188652578038333099138799600016747897573616540472225458236980924739901531336 : Int) * 187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 - (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993 : Int) * 57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765) * (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) = (-5334408236448909788876763193262162957475975133420559283073432988062293316746533874340024543639594534626974527339715635637881721072959588945717260341037449813 : Int) * 57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 * 187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) = N3.frac (-5334408236448909788876763193262162957475975133420559283073432988062293316746533874340024543639594534626974527339715635637881721072959588945717260341037449813) (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5334408236448909788876763193262162957475975133420559283073432988062293316746533874340024543639594534626974527339715635637881721072959588945717260341037449813 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480) * (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 : Int) = (5222487217219437033222795976418165026686252313094744987848717489506437487944571318060136323515831057150085813807145530929787302144401740740400498527107806748011321902448571 : Int) * 14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) + ((q11EdgeS004G016082F04LogK : Rat) * L2.lo)) = N3.frac (5222487217219437033222795976418165026686252313094744987848717489506437487944571318060136323515831057150085813807145530929787302144401740740400498527107806748011321902448571) (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21276005453776746977715320703294637945667889289115596978311188652578038333099138799600016747897573616540472225458236980924739901531336 : Int) * 187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 + (96812398731158739320929152651662945039264611410586012164591318827454547819800448554129928934595820765792354442201056324403736810745381607418301993 : Int) * 57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765) * (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) = (-5334408221539800384278317337839073449119881597373809125843187114715230217318533510090755466303585478699218129407693051538919047114784120090928492798618942891 : Int) * 57633344885084496896405753910503147918269296368939922360435181115612968196586747085692034997749867511612120189988265506531941303418765 * 187663259627946921200220175344003666120361601779639188885541747978366334898935676549808325578984285719064375491673099326912959992359714534234456682911498240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) = N3.frac (-5334408221539800384278317337839073449119881597373809125843187114715230217318533510090755466303585478699218129407693051538919047114784120090928492798618942891) (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (760107598190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5334408221539800384278317337839073449119881597373809125843187114715230217318533510090755466303585478699218129407693051538919047114784120090928492798618942891 : Int) * 760107598190 + (1 : Int) * 14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480) * (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) = (-5334408221520789824423684880185312715962108659296572611885386524630608273468084012997802262266972056631273954210198757283311681459156377708010716772938857899 : Int) * 14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 * 760107598190 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) + ((q11EdgeS004G016082F04LogUp - q11EdgeS004G016082F04LogDown) / q11EdgeS004G016082F04LogDown)) = N3.frac (-5334408221520789824423684880185312715962108659296572611885386524630608273468084012997802262266972056631273954210198757283311681459156377708010716772938857899) (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5334408221520789824423684880185312715962108659296572611885386524630608273468084012997802262266972056631273954210198757283311681459156377708010716772938857899 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480) * (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 : Int) = (5222487218643093493464092624350690825398827099770476300117513792631235151494335011765526064278153555525188049558012193752203396074737375270157076122300599643215514921123909 : Int) * 14450070991351912932416953501488282291267843337032217544186714594334207787218047094335241069581790000367956912858828648172297919411698019136053164584185364480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) + ((q11EdgeS004G016082F04LogUp - q11EdgeS004G016082F04LogDown) / q11EdgeS004G016082F04LogDown)) + ((q11EdgeS004G016082F04LogK : Rat) * L2.hi)) = N3.frac (5222487218643093493464092624350690825398827099770476300117513792631235151494335011765526064278153555525188049558012193752203396074737375270157076122300599643215514921123909) (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4166843072169 : Int) * 1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 ≤ (5222487217219437033222795976418165026686252313094744987848717489506437487944571318060136323515831057150085813807145530929787302144401740740400498527107806748011321902448571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155816986149193182696379100344686125136927591881995352729021593365930844608618751611414125046284696350753041566370476632420756142402716772849779057853595838749380335108096 rfl
  have hInt115 : (5222487217219437033222795976418165026686252313094744987848717489506437487944571318060136323515831057150085813807145530929787302144401740740400498527107806748011321902448571 : Int) * 1099511627776 < ((4166843072169 : Int)+1) * 1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222249171320738699438721598268316870475011202924696536479458726070543744473912900298913888333936670566662282917389274513161244533914309283063494236994404161250619664891903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) + ((q11EdgeS004G016082F04LogK : Rat) * L2.lo))) = N3.frac (4166843072169) 1099511627776 := root129_rdn_cert (4166843072169 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4166843073305 : Int)-1) * 1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 < (5222487218643093493464092624350690825398827099770476300117513792631235151494335011765526064278153555525188049558012193752203396074737375270157076122300599643215514921123909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1377560251502810064540912132163914963555686514163484002021253353209533482094552683460988257170807505936665795106714784919897056353065084044563898154983645702965431982096383 rfl
  have hInt119 : (5222487218643093493464092624350690825398827099770476300117513792631235151494335011765526064278153555525188049558012193752203396074737375270157076122300599643215514921123909 : Int) * 1099511627776 ≤ (4166843073305 : Int) * 1378066157469931882135100698613002995611938794806691889208480319436474589082531651910328013380221366917415324483759751145582000676317026055913273294848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505905967121817594188566449088032056252280643207887187226966226941106987978968449339756209413860980749529377044966225684944323251942011349375139864354297034568017903616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) + ((q11EdgeS004G016082F04LogUp - q11EdgeS004G016082F04LogDown) / q11EdgeS004G016082F04LogDown)) + ((q11EdgeS004G016082F04LogK : Rat) * L2.hi))) = N3.frac (4166843073305) 1099511627776 := root129_rup_cert (4166843073305 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082F04LogPositive.lo = N3.frac (4166843072169) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G016082F04LogPositive.hi = N3.frac (4166843073305) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4166843072169 : Int) * 1099511627776 = (4166843072169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) + ((q11EdgeS004G016082F04LogK : Rat) * L2.lo))) = q11EdgeS004G016082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4166843073305 : Int) * 1099511627776 = (4166843073305 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082F04LogY * q11EdgeS004G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F04LogY) * q11EdgeS004G016082F04LogP6) / ((1 : Rat) - (q11EdgeS004G016082F04LogY ^ 2))))) + ((q11EdgeS004G016082F04LogUp - q11EdgeS004G016082F04LogDown) / q11EdgeS004G016082F04LogDown)) + ((q11EdgeS004G016082F04LogK : Rat) * L2.hi))) = q11EdgeS004G016082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082F04LogValue : QI := ⟨((4166843072169 : Rat) / 1099511627776), ((4166843073305 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082F04LogValue_exact : logI q11EdgeS004G016082F04LogArgument = q11EdgeS004G016082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082F04LogArgument q11EdgeS004G016082F04LogK q11EdgeS004G016082F04LogPositive q11EdgeS004G016082F04LogValue q11EdgeS004G016082F04LogK_exact q11EdgeS004G016082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F04LogArgument = N3.frac (1285727670976299015292433539663981) (29059876846670990964320814062500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt7 : (0 : Int) * 29059876846670990964320814062500 < (1285727670976299015292433539663981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285727670976299015292433539663980 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F04LogPositive.lo = N3.frac (4166843072169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082F04LogPositive.hi = N3.frac (4166843073305) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082F04LogValue.lo = N3.frac (4166843072169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082F04LogValue.hi = N3.frac (4166843073305) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4166843072169 : Int) * 1099511627776 = (4166843072169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082F04LogPositive.lo = q11EdgeS004G016082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4166843073305 : Int) * 1099511627776 = (4166843073305 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082F04LogPositive.hi = q11EdgeS004G016082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082F04AtanMagnitude : Rat := ((35639378584779566 : Rat) / 3944916357421875)
def q11EdgeS004G016082F04AtanReduced : Rat := ((3944916357421875 : Rat) / 35639378584779566)
def q11EdgeS004G016082F04AtanRatio : Rat := ((3944916357421875 : Rat) / 35639378584779566)
def q11EdgeS004G016082F04AtanDown : Rat := ((60852371419 : Rat) / 549755813888)
def q11EdgeS004G016082F04AtanUp : Rat := ((121704742839 : Rat) / 1099511627776)
def q11EdgeS004G016082F04AtanIndex : Nat := 0
theorem q11EdgeS004G016082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082F04AtanArgument = q11EdgeS004G016082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082F04AtanArgument = N3.frac (35639378584779566) (3944916357421875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (0 : Int) * 3944916357421875 ≤ (35639378584779566 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35639378584779566 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082F04AtanMagnitude = N3.frac (35639378584779566) (3944916357421875) := rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35639378584779566 : Int) * 3944916357421875 = (35639378584779566 : Int) * 3944916357421875 := rfl
  have hBridge11 : q11EdgeS004G016082F04AtanArgument = q11EdgeS004G016082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082F04AtanMagnitude = q11EdgeS004G016082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G016082F04AtanMagnitude = N3.frac (35639378584779566) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (1 : Int) * 3944916357421875 < (35639378584779566 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31694462227357690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3944916357421875 * (35639378584779566 : Int) = (3944916357421875 : Int) * 1 * (35639378584779566 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082F04AtanMagnitude) = N3.frac (3944916357421875) (35639378584779566) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082F04AtanReduced = N3.frac (3944916357421875) (35639378584779566) := rfl
  have hInt14 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3944916357421875 : Int) * 35639378584779566 = (3944916357421875 : Int) * 35639378584779566 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082F04AtanMagnitude) = q11EdgeS004G016082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082F04AtanIndex_exact : atIdx q11EdgeS004G016082F04AtanReduced = q11EdgeS004G016082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G016082F04AtanReduced = N3.frac (3944916357421875) (35639378584779566) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35639378584779566 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35639378584779565 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3944916357421875 : Int) * 8 < (1 : Int) * 35639378584779566 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4080047725404565 rfl
  have hBridge13 : q11EdgeS004G016082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G016082F04AtanIndex]
theorem q11EdgeS004G016082F04AtanRatio_exact : (q11EdgeS004G016082F04AtanReduced - (q11EdgeS004G016082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082F04AtanReduced * ((q11EdgeS004G016082F04AtanIndex : Rat) / 4)) = q11EdgeS004G016082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G016082F04AtanReduced = N3.frac (3944916357421875) (35639378584779566) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G016082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G016082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G016082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3944916357421875 : Int) * 1 - (0 : Int) * 35639378584779566) * (35639378584779566 : Int) = (3944916357421875 : Int) * 35639378584779566 * 1 := rfl
  have hBridge16 : (q11EdgeS004G016082F04AtanReduced - ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944916357421875) (35639378584779566) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3944916357421875 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35639378584779566 * 1 := rfl
  have hBridge22 : (q11EdgeS004G016082F04AtanReduced * ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082F04AtanReduced * ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3944916357421875 : Int) * 1 * (35639378584779566 : Int) = (3944916357421875 : Int) * 35639378584779566 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082F04AtanReduced - ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F04AtanReduced * ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3944916357421875) (35639378584779566) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082F04AtanRatio = N3.frac (3944916357421875) (35639378584779566) := rfl
  have hInt35 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35639378584779566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3944916357421875 : Int) * 35639378584779566 = (3944916357421875 : Int) * 35639378584779566 := rfl
  have hBridge38 : ((q11EdgeS004G016082F04AtanReduced - ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F04AtanReduced * ((q11EdgeS004G016082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082F04AtanDown_exact : rdn q11EdgeS004G016082F04AtanRatio = q11EdgeS004G016082F04AtanDown := by
  have hBridge1 : q11EdgeS004G016082F04AtanRatio = N3.frac (3944916357421875) (35639378584779566) := rfl
  have hInt2 : 0 < (35639378584779566 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121704742838 : Int) * 35639378584779566 ≤ (3944916357421875 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22372939052751692 rfl
  have hInt4 : (3944916357421875 : Int) * 1099511627776 < ((121704742838 : Int)+1) * 35639378584779566 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13266439532027873 rfl
  have hBridge5 : (rdn q11EdgeS004G016082F04AtanRatio) = N3.frac (121704742838) 1099511627776 := root129_rdn_cert (121704742838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121704742838 : Int) * 549755813888 = (60852371419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082F04AtanRatio) = q11EdgeS004G016082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082F04AtanUp_exact : rup q11EdgeS004G016082F04AtanRatio = q11EdgeS004G016082F04AtanUp := by
  have hBridge1 : q11EdgeS004G016082F04AtanRatio = N3.frac (3944916357421875) (35639378584779566) := rfl
  have hInt2 : 0 < (35639378584779566 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121704742839 : Int)-1) * 35639378584779566 < (3944916357421875 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22372939052751691 rfl
  have hInt4 : (3944916357421875 : Int) * 1099511627776 ≤ (121704742839 : Int) * 35639378584779566 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13266439532027874 rfl
  have hBridge5 : (rup q11EdgeS004G016082F04AtanRatio) = N3.frac (121704742839) 1099511627776 := root129_rup_cert (121704742839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F04AtanUp = N3.frac (121704742839) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121704742839 : Int) * 1099511627776 = (121704742839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082F04AtanRatio) = q11EdgeS004G016082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082F04AtanH0 : Rat := ((1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G016082F04AtanH1 : Rat := ((1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G016082F04AtanH2 : Rat := ((2709398287891776098066606519233177277487131528056623806229345294002191531 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G016082F04AtanH3 : Rat := ((8957729439878784639885759629535352942173734019919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G016082F04AtanH4 : Rat := ((3291218903974386877779935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G016082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F04AtanP1 : Rat := ((3703011107315928073561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G016082F04AtanP2 : Rat := ((13712291260905135779918802631717964627220721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G016082F04AtanP3 : Rat := ((50776766845882850428547528883513334090471877924101930887071457481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G016082F04AtanP4 : Rat := ((188026931623895358489007032453231709399114479636756521552979456550974090869920851759841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G016082F04AtanP5 : Rat := ((696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G016082F04AtanP6 : Rat := ((2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G016082F04AtanH6_exact : hsum (-q11EdgeS004G016082F04AtanDown ^ 2) 6 0 = q11EdgeS004G016082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge8 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (-3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082F04AtanH5_exact : hsum (-q11EdgeS004G016082F04AtanDown ^ 2) 5 1 = q11EdgeS004G016082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge8 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (-3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3703011107315928073561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH6)) = q11EdgeS004G016082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F04AtanDown ^ 2) 5 0 q11EdgeS004G016082F04AtanH6 q11EdgeS004G016082F04AtanH5 q11EdgeS004G016082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a4f06509eb26c53 : q11EdgeS004G016082F04AtanH4 = N3.frac (3291218903974386877779935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanH4_exact : hsum (-q11EdgeS004G016082F04AtanDown ^ 2) 4 2 = q11EdgeS004G016082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge8 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (-3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F04AtanH4 = N3.frac (3291218903974386877779935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a4f06509eb26c53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3703011107315928073561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3703011107315928073561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH5) = N3.frac (-3703011107315928073561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3703011107315928073561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3291218903974386877779935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH5)) = N3.frac (3291218903974386877779935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3291218903974386877779935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3291218903974386877779935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH5)) = q11EdgeS004G016082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F04AtanDown ^ 2) 4 1 q11EdgeS004G016082F04AtanH5 q11EdgeS004G016082F04AtanH4 q11EdgeS004G016082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f6de6040a59757a : q11EdgeS004G016082F04AtanH3 = N3.frac (8957729439878784639885759629535352942173734019919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanH3_exact : hsum (-q11EdgeS004G016082F04AtanDown ^ 2) 3 3 = q11EdgeS004G016082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge8 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (-3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F04AtanH3 = N3.frac (8957729439878784639885759629535352942173734019919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2f6de6040a59757a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F04AtanH4 = N3.frac (3291218903974386877779935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a4f06509eb26c53
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3703011107315928073561 : Int) * (3291218903974386877779935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12187420158025309499934324699521177421049798535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH4) = N3.frac (-12187420158025309499934324699521177421049798535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12187420158025309499934324699521177421049798535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8957729439878784639885759629535352942173734019919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH4)) = N3.frac (8957729439878784639885759629535352942173734019919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8957729439878784639885759629535352942173734019919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8957729439878784639885759629535352942173734019919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH4)) = q11EdgeS004G016082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F04AtanDown ^ 2) 3 2 q11EdgeS004G016082F04AtanH4 q11EdgeS004G016082F04AtanH3 q11EdgeS004G016082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_586ed777e638b996 : q11EdgeS004G016082F04AtanH2 = N3.frac (2709398287891776098066606519233177277487131528056623806229345294002191531) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanH2_exact : hsum (-q11EdgeS004G016082F04AtanDown ^ 2) 2 4 = q11EdgeS004G016082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge8 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (-3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F04AtanH2 = N3.frac (2709398287891776098066606519233177277487131528056623806229345294002191531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_586ed777e638b996
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F04AtanH3 = N3.frac (8957729439878784639885759629535352942173734019919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2f6de6040a59757a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3703011107315928073561 : Int) * (8957729439878784639885759629535352942173734019919 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4738653087457432351511360445704960336701524984569853923002859724465937 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH3) = N3.frac (-4738653087457432351511360445704960336701524984569853923002859724465937) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4738653087457432351511360445704960336701524984569853923002859724465937 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2709398287891776098066606519233177277487131528056623806229345294002191531 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH3)) = N3.frac (2709398287891776098066606519233177277487131528056623806229345294002191531) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2709398287891776098066606519233177277487131528056623806229345294002191531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2709398287891776098066606519233177277487131528056623806229345294002191531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH3)) = q11EdgeS004G016082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F04AtanDown ^ 2) 2 3 q11EdgeS004G016082F04AtanH3 q11EdgeS004G016082F04AtanH2 q11EdgeS004G016082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca6b445e88293596 : q11EdgeS004G016082F04AtanH1 = N3.frac (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanH1_exact : hsum (-q11EdgeS004G016082F04AtanDown ^ 2) 1 5 = q11EdgeS004G016082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge8 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (-3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F04AtanH1 = N3.frac (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca6b445e88293596
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F04AtanH2 = N3.frac (2709398287891776098066606519233177277487131528056623806229345294002191531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_586ed777e638b996
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3703011107315928073561 : Int) * (2709398287891776098066606519233177277487131528056623806229345294002191531 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-10032931954206005486700885661235992995720810490197268278014636794256024131714728355100979211891 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH2) = N3.frac (-10032931954206005486700885661235992995720810490197268278014636794256024131714728355100979211891) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-10032931954206005486700885661235992995720810490197268278014636794256024131714728355100979211891 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH2)) = N3.frac (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH2)) = q11EdgeS004G016082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F04AtanDown ^ 2) 1 4 q11EdgeS004G016082F04AtanH2 q11EdgeS004G016082F04AtanH1 q11EdgeS004G016082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_611c522a14b5d595 : q11EdgeS004G016082F04AtanH0 = N3.frac (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanH0_exact : hsum (-q11EdgeS004G016082F04AtanDown ^ 2) 0 6 = q11EdgeS004G016082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge8 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (-3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F04AtanH0 = N3.frac (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_611c522a14b5d595
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F04AtanH1 = N3.frac (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca6b445e88293596
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3703011107315928073561 : Int) * (1366677462291693071056965448393358143369303588684989087351914524497409033500338751151886303383949 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-5060821822984484893799934097307959490126881792537669843193345221573927150363491261467544959724266842060935602898672389 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH1) = N3.frac (-5060821822984484893799934097307959490126881792537669843193345221573927150363491261467544959724266842060935602898672389) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-5060821822984484893799934097307959490126881792537669843193345221573927150363491261467544959724266842060935602898672389 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH1)) = N3.frac (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F04AtanDown ^ 2)) * q11EdgeS004G016082F04AtanH1)) = q11EdgeS004G016082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F04AtanDown ^ 2) 0 5 q11EdgeS004G016082F04AtanH1 q11EdgeS004G016082F04AtanH0 q11EdgeS004G016082F04AtanH1_exact hBridge33
theorem q11EdgeS004G016082F04AtanP0_exact : (q11EdgeS004G016082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea1f745a9d6f442d : q11EdgeS004G016082F04AtanP1 = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanP1_exact : (q11EdgeS004G016082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G016082F04AtanP1 = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea1f745a9d6f442d
  have hBridge2 : q11EdgeS004G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge10 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3703011107315928073561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04AtanP0 * (q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3703011107315928073561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3703011107315928073561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F04AtanP0 * (q11EdgeS004G016082F04AtanDown ^ 2)) = q11EdgeS004G016082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04AtanDown ^ 2) 0 q11EdgeS004G016082F04AtanP0 q11EdgeS004G016082F04AtanP1 q11EdgeS004G016082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c1410fe3af9a56e : q11EdgeS004G016082F04AtanP2 = N3.frac (13712291260905135779918802631717964627220721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanP2_exact : (q11EdgeS004G016082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G016082F04AtanP2 = N3.frac (13712291260905135779918802631717964627220721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c1410fe3af9a56e
  have hBridge2 : q11EdgeS004G016082F04AtanP1 = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea1f745a9d6f442d
  have hBridge3 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge10 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3703011107315928073561 : Int) * (3703011107315928073561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13712291260905135779918802631717964627220721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04AtanP1 * (q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (13712291260905135779918802631717964627220721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13712291260905135779918802631717964627220721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13712291260905135779918802631717964627220721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F04AtanP1 * (q11EdgeS004G016082F04AtanDown ^ 2)) = q11EdgeS004G016082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04AtanDown ^ 2) 1 q11EdgeS004G016082F04AtanP1 q11EdgeS004G016082F04AtanP2 q11EdgeS004G016082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63e50c5591bc4580 : q11EdgeS004G016082F04AtanP3 = N3.frac (50776766845882850428547528883513334090471877924101930887071457481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanP3_exact : (q11EdgeS004G016082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G016082F04AtanP3 = N3.frac (50776766845882850428547528883513334090471877924101930887071457481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63e50c5591bc4580
  have hBridge2 : q11EdgeS004G016082F04AtanP2 = N3.frac (13712291260905135779918802631717964627220721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c1410fe3af9a56e
  have hBridge3 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge10 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13712291260905135779918802631717964627220721 : Int) * (3703011107315928073561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (50776766845882850428547528883513334090471877924101930887071457481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04AtanP2 * (q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (50776766845882850428547528883513334090471877924101930887071457481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50776766845882850428547528883513334090471877924101930887071457481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (50776766845882850428547528883513334090471877924101930887071457481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F04AtanP2 * (q11EdgeS004G016082F04AtanDown ^ 2)) = q11EdgeS004G016082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04AtanDown ^ 2) 2 q11EdgeS004G016082F04AtanP2 q11EdgeS004G016082F04AtanP3 q11EdgeS004G016082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cceb8322900a83ea : q11EdgeS004G016082F04AtanP4 = N3.frac (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanP4_exact : (q11EdgeS004G016082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G016082F04AtanP4 = N3.frac (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cceb8322900a83ea
  have hBridge2 : q11EdgeS004G016082F04AtanP3 = N3.frac (50776766845882850428547528883513334090471877924101930887071457481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63e50c5591bc4580
  have hBridge3 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge10 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50776766845882850428547528883513334090471877924101930887071457481 : Int) * (3703011107315928073561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04AtanP3 * (q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F04AtanP3 * (q11EdgeS004G016082F04AtanDown ^ 2)) = q11EdgeS004G016082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04AtanDown ^ 2) 3 q11EdgeS004G016082F04AtanP3 q11EdgeS004G016082F04AtanP4 q11EdgeS004G016082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8327b592870c063 : q11EdgeS004G016082F04AtanP5 = N3.frac (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanP5_exact : (q11EdgeS004G016082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G016082F04AtanP5 = N3.frac (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d8327b592870c063
  have hBridge2 : q11EdgeS004G016082F04AtanP4 = N3.frac (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cceb8322900a83ea
  have hBridge3 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge10 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188026931623895358489007032453231709399114479636756521552979456550974090869920851759841 : Int) * (3703011107315928073561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04AtanP4 * (q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F04AtanP4 * (q11EdgeS004G016082F04AtanDown ^ 2)) = q11EdgeS004G016082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04AtanDown ^ 2) 4 q11EdgeS004G016082F04AtanP4 q11EdgeS004G016082F04AtanP5 q11EdgeS004G016082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b78d9308afe8f3e6 : q11EdgeS004G016082F04AtanP6 = N3.frac (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanP6_exact : (q11EdgeS004G016082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G016082F04AtanP6 = N3.frac (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b78d9308afe8f3e6
  have hBridge2 : q11EdgeS004G016082F04AtanP5 = N3.frac (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d8327b592870c063
  have hBridge3 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60852371419 : Int) * (60852371419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3703011107315928073561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F04AtanDown ^ 2) = (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanDown) := pow_two q11EdgeS004G016082F04AtanDown
  have hBridge10 : (q11EdgeS004G016082F04AtanDown ^ 2) = N3.frac (3703011107315928073561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696265816277817045376062908577507957508248115838655939196309267451717145868502152204149172891017823753663801 : Int) * (3703011107315928073561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F04AtanP5 * (q11EdgeS004G016082F04AtanDown ^ 2)) = N3.frac (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F04AtanP5 * (q11EdgeS004G016082F04AtanDown ^ 2)) = q11EdgeS004G016082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F04AtanDown ^ 2) 5 q11EdgeS004G016082F04AtanP5 q11EdgeS004G016082F04AtanP6 q11EdgeS004G016082F04AtanP5_exact hBridge19
def q11EdgeS004G016082F04AtanSeries : QI := ⟨((297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Rat) / (6435 * 2 ^ 507)), ((297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G016082F04AtanShifted : QI := ⟨((297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Rat) / (6435 * 2 ^ 507)), ((297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G016082F04AtanPositive : QI := ⟨((75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103 : Rat) / (122737884521484375 * 2 ^ 507)), ((75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS004G016082F04AtanValue : QI := ⟨((802948756381 : Rat) / 549755813888), ((401474378191 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c47a17f7bebc1757 : q11EdgeS004G016082F04AtanSeries.lo = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_051ec9e7cb97b62b : q11EdgeS004G016082F04AtanSeries.hi = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanSeries_exact : atser q11EdgeS004G016082F04AtanRatio = q11EdgeS004G016082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082F04AtanRatio q11EdgeS004G016082F04AtanDown q11EdgeS004G016082F04AtanUp q11EdgeS004G016082F04AtanH0 q11EdgeS004G016082F04AtanP6 q11EdgeS004G016082F04AtanSeries
    q11EdgeS004G016082F04AtanDown_exact q11EdgeS004G016082F04AtanUp_exact q11EdgeS004G016082F04AtanH0_exact q11EdgeS004G016082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F04AtanDown = N3.frac (60852371419) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082F04AtanUp = N3.frac (121704742839) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082F04AtanH0 = N3.frac (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_611c522a14b5d595
  have hBridge7 : q11EdgeS004G016082F04AtanP6 = N3.frac (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b78d9308afe8f3e6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (60852371419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60852371419 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G016082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (60852371419 : Int) * (1243194734478792616551200056275241725854799258295807680597408589824930538570668140908136409995029860658693039130021258491 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (75651347728648573681048472654634711195722819729502205950306427316927697318978003089532144780134821024798604808249954255060139468729 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanH0) = N3.frac (75651347728648573681048472654634711195722819729502205950306427316927697318978003089532144780134821024798604808249954255060139468729) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60852371419 : Int) * (2578280051321147834764511837117306014523565368932094235800364413546523314840594748541078033874741560077316273105847337465590865361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (156894455305192869690497714712484335868470608158381561826432742028683151790822946417082588896008037136460352207769862880168369471241193517259 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanP6) = N3.frac (156894455305192869690497714712484335868470608158381561826432742028683151790822946417082588896008037136460352207769862880168369471241193517259) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (156894455305192869690497714712484335868470608158381561826432742028683151790822946417082588896008037136460352207769862880168369471241193517259 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (156894455305192869690497714712484335868470608158381561826432742028683151790822946417082588896008037136460352207769862880168369471241193517259 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanP6) / (13 : Rat)) = N3.frac (156894455305192869690497714712484335868470608158381561826432742028683151790822946417082588896008037136460352207769862880168369471241193517259) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((75651347728648573681048472654634711195722819729502205950306427316927697318978003089532144780134821024798604808249954255060139468729 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (156894455305192869690497714712484335868470608158381561826432742028683151790822946417082588896008037136460352207769862880168369471241193517259 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanH0) - ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanP6) / (13 : Rat))) = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((75651347728648573681048472654634711195722819729502205950306427316927697318978003089532144780134821024798604808249954255060139468729 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (156894455305192869690497714712484335868470608158381561826432742028683151790822946417082588896008037136460352207769862880168369471241193517259 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (297234819562952987146716970726615823048435506574081504740174436658692589942013524624120931309016813687280927732903451989383617871747220037089937126065346693 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanH0) + ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanP6) / (13 : Rat))) = N3.frac (297234819562952987146716970726615823048435506574081504740174436658692589942013524624120931309016813687280927732903451989383617871747220037089937126065346693) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((121704742839 : Int) * 549755813888 - (60852371419 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G016082F04AtanUp - q11EdgeS004G016082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((297234819562952987146716970726615823048435506574081504740174436658692589942013524624120931309016813687280927732903451989383617871747220037089937126065346693 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanH0) + ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F04AtanUp - q11EdgeS004G016082F04AtanDown)) = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G016082F04AtanSeries.lo = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c47a17f7bebc1757
  have hBridge52 : q11EdgeS004G016082F04AtanSeries.hi = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_051ec9e7cb97b62b
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanH0) - ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanP6) / (13 : Rat))) = q11EdgeS004G016082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanH0) + ((q11EdgeS004G016082F04AtanDown * q11EdgeS004G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F04AtanUp - q11EdgeS004G016082F04AtanDown)) = q11EdgeS004G016082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2425de91e45cac4d : q11EdgeS004G016082F04AtanShifted.lo = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6235f321953c76e : q11EdgeS004G016082F04AtanShifted.hi = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanShifted_exact : atanS q11EdgeS004G016082F04AtanReduced = q11EdgeS004G016082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082F04AtanReduced q11EdgeS004G016082F04AtanRatio q11EdgeS004G016082F04AtanIndex q11EdgeS004G016082F04AtanSeries q11EdgeS004G016082F04AtanShifted
    q11EdgeS004G016082F04AtanIndex_exact q11EdgeS004G016082F04AtanRatio_exact q11EdgeS004G016082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F04AtanSeries.lo = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c47a17f7bebc1757
  have hBridge5 : q11EdgeS004G016082F04AtanSeries.hi = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_051ec9e7cb97b62b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G016082F04AtanSeries.lo) = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G016082F04AtanSeries.hi) = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G016082F04AtanShifted.lo = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2425de91e45cac4d
  have hBridge17 : q11EdgeS004G016082F04AtanShifted.hi = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6235f321953c76e
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G016082F04AtanSeries.lo) = q11EdgeS004G016082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G016082F04AtanSeries.hi) = q11EdgeS004G016082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G016082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b61c1d5b31b05dfd : q11EdgeS004G016082F04AtanPositive.lo = N3.frac (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f91e16b7f429353d : q11EdgeS004G016082F04AtanPositive.hi = N3.frac (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F04AtanPositive_exact : atanP q11EdgeS004G016082F04AtanMagnitude = q11EdgeS004G016082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082F04AtanMagnitude q11EdgeS004G016082F04AtanReduced q11EdgeS004G016082F04AtanShifted q11EdgeS004G016082F04AtanPositive
    q11EdgeS004G016082F04AtanReduced_exact q11EdgeS004G016082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F04AtanMagnitude = N3.frac (35639378584779566) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (1 : Int) * 3944916357421875 < (35639378584779566 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31694462227357690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082F04AtanShifted.lo = N3.frac (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2425de91e45cac4d
  have hBridge24 : q11EdgeS004G016082F04AtanShifted.hi = N3.frac (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6235f321953c76e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (297234819565405190750389261987472827220032067264693349106391366511692916484395026960461897100700672302175162453901192016454693508750663362712034308187658373 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F04AtanShifted.hi) = N3.frac (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (297234819562797661635964829785622230310870147081571718838097638912484421527405128303848016592063901924273879776138356240697925707495853351313408344483260283 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F04AtanShifted.lo) = N3.frac (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082F04AtanPositive.lo = N3.frac (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b61c1d5b31b05dfd
  have hBridge46 : q11EdgeS004G016082F04AtanPositive.hi = N3.frac (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f91e16b7f429353d
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F04AtanShifted.hi) = q11EdgeS004G016082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F04AtanShifted.lo) = q11EdgeS004G016082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082F04AtanValue_exact : atanI q11EdgeS004G016082F04AtanArgument = q11EdgeS004G016082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082F04AtanArgument q11EdgeS004G016082F04AtanMagnitude q11EdgeS004G016082F04AtanPositive q11EdgeS004G016082F04AtanValue
    q11EdgeS004G016082F04AtanMagnitude_exact q11EdgeS004G016082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F04AtanArgument = N3.frac (35639378584779566) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (0 : Int) * 3944916357421875 ≤ (35639378584779566 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35639378584779566 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F04AtanPositive.lo = N3.frac (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b61c1d5b31b05dfd
  have hBridge10 : q11EdgeS004G016082F04AtanPositive.hi = N3.frac (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f91e16b7f429353d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1605897512762 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24505278274676654485573669964312527678751348301547458959358161659656703918664712882039346675253258857936244483868969377243282476551439702509931792689895106028751896444928 rfl
  have hInt13 : (75111153944483075101341996900709425338552882415172066144538938829038073790320404397735002608574325299365779876981309118897330532693052124519644023283041599526162003809103 : Int) * 1099511627776 < ((1605897512762 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26921158643808875137314210160408176775628758061458209791435246430427819957956578037574527944173482478162280448652634765687169295598883794311770050663704893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS004G016082F04AtanPositive.lo) = N3.frac (1605897512762) 1099511627776 := root129_rdn_cert (1605897512762 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1605897512764 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27762690612645220107258650433833818092478271802693487831019579710486562620291959791960741622006321465195929671530907602030851612048460529814618840510143887170034410192895 rfl
  have hInt17 : (75111153944532809772513291381632316337138092082960312578117100949888298342207876280116079381946017614748404354863653163707949496338333981206102349871919706458817876307121 : Int) * 1099511627776 ≤ (1605897512764 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23663746305840309515629229690886886361901834560312180919773828379597961256329331127653132997420419870902595260990696540899600160101862967007083002843456112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS004G016082F04AtanPositive.hi) = N3.frac (1605897512764) 1099511627776 := root129_rup_cert (1605897512764 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082F04AtanValue.lo = N3.frac (802948756381) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G016082F04AtanValue.hi = N3.frac (401474378191) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605897512762 : Int) * 549755813888 = (802948756381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082F04AtanPositive.lo) = q11EdgeS004G016082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605897512764 : Int) * 274877906944 = (401474378191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082F04AtanPositive.hi) = q11EdgeS004G016082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082F04 : EV := ⟨⟨((7680061029029 : Rat) / 1099511627776), ((7680061032787 : Rat) / 1099511627776)⟩, ⟨((4166843072169 : Rat) / 2199023255552), ((4166843073305 : Rat) / 2199023255552)⟩, ⟨((802948756381 : Rat) / 549755813888), ((401474378191 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G016082F04AtU_exact : edge q11EdgeS004G016082F04U q11EdgeS004G016082Y = q11EdgeS004G016082F04 := by
  refine q11Edge082_exact q11EdgeS004G016082F04U q11EdgeS004G016082Y q11EdgeS004G016082F04LogArgument q11EdgeS004G016082F04AtanArgument q11EdgeS004G016082F04LogValue q11EdgeS004G016082F04AtanValue q11EdgeS004G016082F04
    q11EdgeS004G016082F04LogArgument_exact q11EdgeS004G016082F04AtanArgument_exact q11EdgeS004G016082F04LogValue_exact q11EdgeS004G016082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F04U = N3.frac (17819689292389783) (2695360683038125) := rfl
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
  have hInt17 : 0 < (2695360683038125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695360683038124 rfl
  have hInt18 : (0 : Int) * 2695360683038125 ≤ (17819689292389783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17819689292389783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082F04LogValue.lo = N3.frac (4166843072169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082F04LogValue.hi = N3.frac (4166843073305) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4166843072169 : Int) * (2199023255552 : Int) = (4166843072169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.lo) = N3.frac (4166843072169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4166843073305 : Int) * (2199023255552 : Int) = (4166843073305 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.hi) = N3.frac (4166843073305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082F04AtanValue.lo = N3.frac (802948756381) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G016082F04AtanValue.hi = N3.frac (401474378191) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4166843072169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1967819816617 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.lo) - (1 : Rat)) = N3.frac (1967819816617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17819689292389783 : Int) * (1967819816617 : Int) * (5927160824101360023633920000 : Int) = (35065937715522381276744424111 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.lo) - (1 : Rat))) = N3.frac (35065937715522381276744424111) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (802948756381 : Int) * (4741728659281088018907136 : Int) = (5068105093150334448984375 : Int) * 8625154185722 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.lo) = N3.frac (5068105093150334448984375) (4741728659281088018907136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35065937715522381276744424111 : Int) * 4741728659281088018907136 + (5068105093150334448984375 : Int) * 5927160824101360023633920000) * (5927160824101360023633920000 : Int) = (41401069081960299337974892861 : Int) * 5927160824101360023633920000 * 4741728659281088018907136 := rfl
  have hBridge57 : ((q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.lo)) = N3.frac (41401069081960299337974892861) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4166843073305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1967819817753 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.hi) - (1 : Rat)) = N3.frac (1967819817753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17819689292389783 : Int) * (1967819817753 : Int) * (5927160824101360023633920000 : Int) = (35065937735765548312899217599 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.hi) - (1 : Rat))) = N3.frac (35065937735765548312899217599) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2370864329640544009453568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (401474378191 : Int) * (2370864329640544009453568 : Int) = (2534052546578323157578125 : Int) * 8625154185722 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.hi) = N3.frac (2534052546578323157578125) (2370864329640544009453568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2370864329640544009453568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35065937735765548312899217599 : Int) * 2370864329640544009453568 + (2534052546578323157578125 : Int) * 5927160824101360023633920000) * (5927160824101360023633920000 : Int) = (41401069102211356206844530099 : Int) * 5927160824101360023633920000 * 2370864329640544009453568 := rfl
  have hBridge77 : ((q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.hi)) = N3.frac (41401069102211356206844530099) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7680061029029 : Int) * 5927160824101360023633920000 ≤ (41401069081960299337974892861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4527954796662225828248027136 rfl
  have hInt80 : (41401069081960299337974892861 : Int) * 1099511627776 < ((7680061029029 : Int)+1) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1399206027439134195385892863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.lo))) = N3.frac (7680061029029) 1099511627776 := root129_rdn_cert (7680061029029 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7680061032787 : Int)-1) * 5927160824101360023633920000 < (41401069102211356206844530099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2457240723053237731615309823 rfl
  have hInt84 : (41401069102211356206844530099 : Int) * 1099511627776 ≤ (7680061032787 : Int) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3469920101048122292018610176 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.hi))) = N3.frac (7680061032787) 1099511627776 := root129_rup_cert (7680061032787 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082F04.g.lo = N3.frac (7680061029029) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7680061029029 : Int) * 1099511627776 = (7680061029029 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.lo))) = q11EdgeS004G016082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082F04.g.hi = N3.frac (7680061032787) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7680061032787 : Int) * 1099511627776 = (7680061032787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F04AtanValue.hi))) = q11EdgeS004G016082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082F04.l.lo = N3.frac (4166843072169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4166843072169 : Int) * 2199023255552 = (4166843072169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.lo) = q11EdgeS004G016082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082F04.l.hi = N3.frac (4166843073305) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4166843073305 : Int) * 2199023255552 = (4166843073305 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F04LogValue.hi) = q11EdgeS004G016082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082F04.a.lo = N3.frac (802948756381) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (802948756381 : Int) * 549755813888 = (802948756381 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G016082F04AtanValue.lo = q11EdgeS004G016082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082F04.a.hi = N3.frac (401474378191) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (401474378191 : Int) * 274877906944 = (401474378191 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G016082F04AtanValue.hi = q11EdgeS004G016082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082F04_exact : edge (q11EdgeS004G016082X + frequencyEdge 4) q11EdgeS004G016082Y = q11EdgeS004G016082F04 := by
  rw [q11EdgeS004G016082F04U_exact]
  exact q11EdgeS004G016082F04AtU_exact

end Li2Lean.P0.Q11Data
end
