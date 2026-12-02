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
def q11EdgeS004G016082F00U : Rat := ((7038246560237283 : Rat) / 2695360683038125)
def q11EdgeS004G016082F00LogArgument : Rat := ((213710023637822459093593781403981 : Rat) / 29059876846670990964320814062500)
def q11EdgeS004G016082F00AtanArgument : Rat := ((4692164373491522 : Rat) / 1314972119140625)
theorem q11EdgeS004G016082F00U_exact : q11EdgeS004G016082X + frequencyEdge 0 = q11EdgeS004G016082F00U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 2 + (1 : Int) * 5390721366076250) * (2695360683038125 : Int) = (7038246560237283 : Int) * 5390721366076250 * 2 := rfl
  have hBridge7 : (q11EdgeS004G016082X + frequencyEdge 0) = N3.frac (7038246560237283) (2695360683038125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082F00U = N3.frac (7038246560237283) (2695360683038125) := rfl
  have hInt9 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7038246560237283 : Int) * 2695360683038125 = (7038246560237283 : Int) * 2695360683038125 := rfl
  have hBridge12 : (q11EdgeS004G016082X + frequencyEdge 0) = q11EdgeS004G016082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082F00LogArgument_exact : q11EdgeS004G016082F00U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082F00LogArgument := by
  have hBridge1 : q11EdgeS004G016082F00U = N3.frac (7038246560237283) (2695360683038125) := rfl
  have hInt2 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7038246560237283 : Int) * (7038246560237283 : Int) * (7264969211667747741080203515625 : Int) = (49536914642691946117049263222089 : Int) * 2695360683038125 * 2695360683038125 := rfl
  have hBridge6 : (q11EdgeS004G016082F00U * q11EdgeS004G016082F00U) = N3.frac (49536914642691946117049263222089) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00U ^ 2) = (q11EdgeS004G016082F00U * q11EdgeS004G016082F00U) := pow_two q11EdgeS004G016082F00U
  have hBridge8 : (q11EdgeS004G016082F00U ^ 2) = N3.frac (49536914642691946117049263222089) (7264969211667747741080203515625) := hBridge7.trans hBridge6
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
  have hInt20 : ((49536914642691946117049263222089 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 7264969211667747741080203515625) * (29059876846670990964320814062500 : Int) = (213710023637822459093593781403981 : Int) * 7264969211667747741080203515625 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082F00U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (213710023637822459093593781403981) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082F00LogArgument = N3.frac (213710023637822459093593781403981) (29059876846670990964320814062500) := rfl
  have hInt23 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213710023637822459093593781403981 : Int) * 29059876846670990964320814062500 = (213710023637822459093593781403981 : Int) * 29059876846670990964320814062500 := rfl
  have hBridge26 : ((q11EdgeS004G016082F00U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082F00AtanArgument_exact : q11EdgeS004G016082F00U / q11EdgeS004G016082Y = q11EdgeS004G016082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G016082F00U = N3.frac (7038246560237283) (2695360683038125) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7038246560237283 : Int) * 8625154185722 * (1314972119140625 : Int) = (4692164373491522 : Int) * 2695360683038125 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082F00U / q11EdgeS004G016082Y) = N3.frac (4692164373491522) (1314972119140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082F00AtanArgument = N3.frac (4692164373491522) (1314972119140625) := rfl
  have hInt10 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4692164373491522 : Int) * 1314972119140625 = (4692164373491522 : Int) * 1314972119140625 := rfl
  have hBridge13 : (q11EdgeS004G016082F00U / q11EdgeS004G016082Y) = q11EdgeS004G016082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082F00LogK : Int := 3
def q11EdgeS004G016082F00LogDown : Rat := ((505371756223 : Rat) / 549755813888)
def q11EdgeS004G016082F00LogUp : Rat := ((1010743512447 : Rat) / 1099511627776)
def q11EdgeS004G016082F00LogY : Rat := ((-44384057665 : Rat) / 1055127570111)
theorem q11EdgeS004G016082F00LogK_exact : logRed q11EdgeS004G016082F00LogArgument = q11EdgeS004G016082F00LogK := by
  have hBridge1 : q11EdgeS004G016082F00LogArgument = N3.frac (213710023637822459093593781403981) (29059876846670990964320814062500) := rfl
  have hInt2 : (29059876846670990964320814062500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1561719342071257673332462933079 : Int) * 213710023637822459093593781403981 + (11485082310248226635793936861715 : Int) * 29059876846670990964320814062500 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082F00LogArgument.num = (213710023637822459093593781403981 : Int) ∧ q11EdgeS004G016082F00LogArgument.den = (29059876846670990964320814062500 : Nat) := N3.canonical hInt2 (-1561719342071257673332462933079) (11485082310248226635793936861715) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 107 ≤ 213710023637822459093593781403981 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213710023637822459093593781403981 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213710023637822459093593781403981 = 107 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 29059876846670990964320814062500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (29059876846670990964320814062500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 29059876846670990964320814062500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (232479014773367927714566512500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213710023637822459093593781403981 : Int) * 1 * (232479014773367927714566512500000 : Int) = (213710023637822459093593781403981 : Int) * 29059876846670990964320814062500 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082F00LogArgument / pow2z (3 : Int)) = N3.frac (213710023637822459093593781403981) (232479014773367927714566512500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (232479014773367927714566512500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232479014773367927714566512499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213710023637822459093593781403981 : Int) * 3 ≤ (4 : Int) * 232479014773367927714566512500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288785988180004333577484705788057 rfl
  have hBridge42 : (q11EdgeS004G016082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (232479014773367927714566512500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232479014773367927714566512499999 rfl
  have hInt45 : (2 : Int) * 232479014773367927714566512500000 ≤ (213710023637822459093593781403981 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176172041366731521851648319211943 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (107 : Int) - 104 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G016082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213710023637822459093593781403981 : Int) - (Nat.log2 29059876846670990964320814062500 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G016082F00LogDown_exact : rdn (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK) = q11EdgeS004G016082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogArgument = N3.frac (213710023637822459093593781403981) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232479014773367927714566512500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213710023637822459093593781403981 : Int) * 1 * (232479014773367927714566512500000 : Int) = (213710023637822459093593781403981 : Int) * 29059876846670990964320814062500 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK) = N3.frac (213710023637822459093593781403981) (232479014773367927714566512500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (232479014773367927714566512500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1010743512446 : Int) * 232479014773367927714566512500000 ≤ (213710023637822459093593781403981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50185162783285962663703381576256 rfl
  have hInt18 : (213710023637822459093593781403981 : Int) * 1099511627776 < ((1010743512446 : Int)+1) * 232479014773367927714566512500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182293851990081965050863130923743 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK)) = N3.frac (1010743512446) 1099511627776 := root129_rdn_cert (1010743512446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F00LogDown = N3.frac (505371756223) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1010743512446 : Int) * 549755813888 = (505371756223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK)) = q11EdgeS004G016082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F00LogUp_exact : rup (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK) = q11EdgeS004G016082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogArgument = N3.frac (213710023637822459093593781403981) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232479014773367927714566512500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213710023637822459093593781403981 : Int) * 1 * (232479014773367927714566512500000 : Int) = (213710023637822459093593781403981 : Int) * 29059876846670990964320814062500 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK) = N3.frac (213710023637822459093593781403981) (232479014773367927714566512500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (232479014773367927714566512500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1010743512447 : Int)-1) * 232479014773367927714566512500000 < (213710023637822459093593781403981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50185162783285962663703381576255 rfl
  have hInt18 : (213710023637822459093593781403981 : Int) * 1099511627776 ≤ (1010743512447 : Int) * 232479014773367927714566512500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182293851990081965050863130923744 rfl
  have hBridge19 : (rup (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK)) = N3.frac (1010743512447) 1099511627776 := root129_rup_cert (1010743512447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F00LogUp = N3.frac (1010743512447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1010743512447 : Int) * 1099511627776 = (1010743512447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082F00LogArgument / pow2z q11EdgeS004G016082F00LogK)) = q11EdgeS004G016082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F00LogY_exact : logCoordinate q11EdgeS004G016082F00LogDown = q11EdgeS004G016082F00LogY := by
  have hBridge1 : q11EdgeS004G016082F00LogDown = N3.frac (505371756223) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((505371756223 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-44384057665 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082F00LogDown - (1 : Rat)) = N3.frac (-44384057665) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((505371756223 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1055127570111 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082F00LogDown + (1 : Rat)) = N3.frac (1055127570111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-44384057665 : Int) * 549755813888 * (1055127570111 : Int) = (-44384057665 : Int) * 549755813888 * (1055127570111 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082F00LogDown - (1 : Rat)) / (q11EdgeS004G016082F00LogDown + (1 : Rat))) = N3.frac (-44384057665) (1055127570111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082F00LogDown = ((q11EdgeS004G016082F00LogDown - (1 : Rat)) / (q11EdgeS004G016082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082F00LogDown = N3.frac (-44384057665) (1055127570111) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt23 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-44384057665 : Int) * 1055127570111 = (-44384057665 : Int) * 1055127570111 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082F00LogDown = q11EdgeS004G016082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082F00LogH0 : Rat := ((131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052 : Rat) / 131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277)
def q11EdgeS004G016082F00LogH1 : Rat := ((39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519 : Rat) / 118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437)
def q11EdgeS004G016082F00LogH2 : Rat := ((106382421112479351824014710799252111631568120258171297608257907815937586272 : Rat) / 531239741117144281605056161887392955427098673062182435975715725202174281985)
def q11EdgeS004G016082F00LogH3 : Rat := ((13652454060892778705889401291962857056086307805751 : Rat) / 95435644282829798221142759434809732507986983502157)
def q11EdgeS004G016082F00LogH4 : Rat := ((1362662842496118425927284 : Rat) / 12246236081291775426075531)
def q11EdgeS004G016082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F00LogP1 : Rat := ((1969944574810045252225 : Rat) / 1113294189208343220552321)
def q11EdgeS004G016082F00LogP2 : Rat := ((3880681627823529975286373664952263867450625 : Rat) / 1239423951725062314560295577075451071532298487041)
def q11EdgeS004G016082F00LogP3 : Rat := ((7644727719295978032356980814029904746732468158752545495858890625 : Rat) / 1379843483421153978194951069837384299810645904057616716820040844680972161)
def q11EdgeS004G016082F00LogP4 : Rat := ((15059689896527082418433390310268983664302809888221974522508848113932021499336812890625 : Rat) / 1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681)
def q11EdgeS004G016082F00LogP5 : Rat := ((29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625 : Rat) / 1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601)
def q11EdgeS004G016082F00LogP6 : Rat := ((58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625 : Rat) / 1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921)
theorem q11EdgeS004G016082F00LogH6_exact : hsum (q11EdgeS004G016082F00LogY ^ 2) 6 0 = q11EdgeS004G016082F00LogH6 := by
  have hBridge1 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt2 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge6 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge8 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082F00LogH5_exact : hsum (q11EdgeS004G016082F00LogY ^ 2) 5 1 = q11EdgeS004G016082F00LogH5 := by
  have hBridge1 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt2 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge6 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge8 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969944574810045252225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1113294189208343220552321 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH6)) = q11EdgeS004G016082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 5 0 q11EdgeS004G016082F00LogH6 q11EdgeS004G016082F00LogH5 q11EdgeS004G016082F00LogH6_exact hBridge32
theorem q11EdgeS004G016082F00LogH4_exact : hsum (q11EdgeS004G016082F00LogY ^ 2) 4 2 = q11EdgeS004G016082F00LogH4 := by
  have hBridge1 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt2 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge6 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge8 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogH4 = N3.frac (1362662842496118425927284) (12246236081291775426075531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12246236081291775426075531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969944574810045252225 : Int) * (1 : Int) * (12246236081291775426075531 : Int) = (1969944574810045252225 : Int) * 1113294189208343220552321 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH5) = N3.frac (1969944574810045252225) (12246236081291775426075531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12246236081291775426075531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12246236081291775426075531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12246236081291775426075531 + (1969944574810045252225 : Int) * 9) * (12246236081291775426075531 : Int) = (1362662842496118425927284 : Int) * 9 * 12246236081291775426075531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH5)) = N3.frac (1362662842496118425927284) (12246236081291775426075531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12246236081291775426075531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12246236081291775426075531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1362662842496118425927284 : Int) * 12246236081291775426075531 = (1362662842496118425927284 : Int) * 12246236081291775426075531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH5)) = q11EdgeS004G016082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 4 1 q11EdgeS004G016082F00LogH5 q11EdgeS004G016082F00LogH4 q11EdgeS004G016082F00LogH5_exact hBridge32
theorem q11EdgeS004G016082F00LogH3_exact : hsum (q11EdgeS004G016082F00LogY ^ 2) 3 3 = q11EdgeS004G016082F00LogH3 := by
  have hBridge1 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt2 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge6 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge8 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogH3 = N3.frac (13652454060892778705889401291962857056086307805751) (95435644282829798221142759434809732507986983502157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F00LogH4 = N3.frac (1362662842496118425927284) (12246236081291775426075531) := rfl
  have hInt19 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12246236081291775426075531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13633663468975685460163251347829961786855283357451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969944574810045252225 : Int) * (1362662842496118425927284 : Int) * (13633663468975685460163251347829961786855283357451 : Int) = (2684370273870463675164277733270752747289206900 : Int) * 1113294189208343220552321 * 12246236081291775426075531 := rfl
  have hBridge23 : ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH4) = N3.frac (2684370273870463675164277733270752747289206900) (13633663468975685460163251347829961786855283357451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13633663468975685460163251347829961786855283357451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95435644282829798221142759434809732507986983502157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13633663468975685460163251347829961786855283357451 + (2684370273870463675164277733270752747289206900 : Int) * 7) * (95435644282829798221142759434809732507986983502157 : Int) = (13652454060892778705889401291962857056086307805751 : Int) * 7 * 13633663468975685460163251347829961786855283357451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH4)) = N3.frac (13652454060892778705889401291962857056086307805751) (95435644282829798221142759434809732507986983502157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95435644282829798221142759434809732507986983502157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95435644282829798221142759434809732507986983502157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13652454060892778705889401291962857056086307805751 : Int) * 95435644282829798221142759434809732507986983502157 = (13652454060892778705889401291962857056086307805751 : Int) * 95435644282829798221142759434809732507986983502157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH4)) = q11EdgeS004G016082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 3 2 q11EdgeS004G016082F00LogH4 q11EdgeS004G016082F00LogH3 q11EdgeS004G016082F00LogH4_exact hBridge32
theorem q11EdgeS004G016082F00LogH2_exact : hsum (q11EdgeS004G016082F00LogY ^ 2) 2 4 = q11EdgeS004G016082F00LogH2 := by
  have hBridge1 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt2 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge6 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge8 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogH2 = N3.frac (106382421112479351824014710799252111631568120258171297608257907815937586272) (531239741117144281605056161887392955427098673062182435975715725202174281985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F00LogH3 = N3.frac (13652454060892778705889401291962857056086307805751) (95435644282829798221142759434809732507986983502157) := rfl
  have hInt19 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95435644282829798221142759434809732507986983502157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106247948223428856321011232377478591085419734612436487195143145040434856397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969944574810045252225 : Int) * (13652454060892778705889401291962857056086307805751 : Int) * (106247948223428856321011232377478591085419734612436487195143145040434856397 : Int) = (26894577810099100600695684354704109229677129146962082622952555100545975 : Int) * 1113294189208343220552321 * 95435644282829798221142759434809732507986983502157 := rfl
  have hBridge23 : ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH3) = N3.frac (26894577810099100600695684354704109229677129146962082622952555100545975) (106247948223428856321011232377478591085419734612436487195143145040434856397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106247948223428856321011232377478591085419734612436487195143145040434856397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (531239741117144281605056161887392955427098673062182435975715725202174281985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106247948223428856321011232377478591085419734612436487195143145040434856397 + (26894577810099100600695684354704109229677129146962082622952555100545975 : Int) * 5) * (531239741117144281605056161887392955427098673062182435975715725202174281985 : Int) = (106382421112479351824014710799252111631568120258171297608257907815937586272 : Int) * 5 * 106247948223428856321011232377478591085419734612436487195143145040434856397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH3)) = N3.frac (106382421112479351824014710799252111631568120258171297608257907815937586272) (531239741117144281605056161887392955427098673062182435975715725202174281985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (531239741117144281605056161887392955427098673062182435975715725202174281985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (531239741117144281605056161887392955427098673062182435975715725202174281985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106382421112479351824014710799252111631568120258171297608257907815937586272 : Int) * 531239741117144281605056161887392955427098673062182435975715725202174281985 = (106382421112479351824014710799252111631568120258171297608257907815937586272 : Int) * 531239741117144281605056161887392955427098673062182435975715725202174281985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH3)) = q11EdgeS004G016082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 2 3 q11EdgeS004G016082F00LogH3 q11EdgeS004G016082F00LogH2 q11EdgeS004G016082F00LogH3_exact hBridge32
theorem q11EdgeS004G016082F00LogH1_exact : hsum (q11EdgeS004G016082F00LogY ^ 2) 1 5 = q11EdgeS004G016082F00LogH1 := by
  have hBridge1 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt2 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge6 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge8 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogH1 = N3.frac (39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519) (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F00LogH2 = N3.frac (106382421112479351824014710799252111631568120258171297608257907815937586272) (531239741117144281605056161887392955427098673062182435975715725202174281985) := rfl
  have hInt19 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (531239741117144281605056161887392955427098673062182435975715725202174281985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969944574810045252225 : Int) * (106382421112479351824014710799252111631568120258171297608257907815937586272 : Int) * (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) = (41913494665137263591023856815710882157628102744384296226545268796587050995759049814911987491040 : Int) * 1113294189208343220552321 * 531239741117144281605056161887392955427098673062182435975715725202174281985 := rfl
  have hBridge23 : ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH2) = N3.frac (41913494665137263591023856815710882157628102744384296226545268796587050995759049814911987491040) (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 + (41913494665137263591023856815710882157628102744384296226545268796587050995759049814911987491040 : Int) * 3) * (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) = (39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519 : Int) * 3 * 118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH2)) = N3.frac (39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519) (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519 : Int) * 118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 = (39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519 : Int) * 118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH2)) = q11EdgeS004G016082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 1 4 q11EdgeS004G016082F00LogH2 q11EdgeS004G016082F00LogH1 q11EdgeS004G016082F00LogH2_exact hBridge32
theorem q11EdgeS004G016082F00LogH0_exact : hsum (q11EdgeS004G016082F00LogY ^ 2) 0 6 = q11EdgeS004G016082F00LogH0 := by
  have hBridge1 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt2 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge6 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge8 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F00LogH0 = N3.frac (131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052) (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F00LogH1 = N3.frac (39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519) (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437) := rfl
  have hInt19 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969944574810045252225 : Int) * (39470321285482556965938738519190661911849089167980618894065330410563493685192246458770444874173519 : Int) * (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) = (77754345282345814427797424850596215482391702244554090878739254269761497795680598104924300621753304570011252586770829775 : Int) * 1113294189208343220552321 * 118285223372452259107043143987124853089074383195708703793516355425300719902589462226866598660047437 := rfl
  have hBridge23 : ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH1) = N3.frac (77754345282345814427797424850596215482391702244554090878739254269761497795680598104924300621753304570011252586770829775) (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 + (77754345282345814427797424850596215482391702244554090878739254269761497795680598104924300621753304570011252586770829775 : Int) * 1) * (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) = (131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052 : Int) * 1 * 131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH1)) = N3.frac (131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052) (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052 : Int) * 131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 = (131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052 : Int) * 131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F00LogY ^ 2) * q11EdgeS004G016082F00LogH1)) = q11EdgeS004G016082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 0 5 q11EdgeS004G016082F00LogH1 q11EdgeS004G016082F00LogH0 q11EdgeS004G016082F00LogH1_exact hBridge32
theorem q11EdgeS004G016082F00LogP0_exact : (q11EdgeS004G016082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F00LogP0 := by
  have hBridge1 : q11EdgeS004G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082F00LogP1_exact : (q11EdgeS004G016082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F00LogP1 := by
  have hBridge1 : q11EdgeS004G016082F00LogP1 = N3.frac (1969944574810045252225) (1113294189208343220552321) := rfl
  have hBridge2 : q11EdgeS004G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt4 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge8 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge10 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1969944574810045252225 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1 * 1113294189208343220552321 := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogP0 * (q11EdgeS004G016082F00LogY ^ 2)) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1969944574810045252225 : Int) * 1113294189208343220552321 = (1969944574810045252225 : Int) * 1113294189208343220552321 := rfl
  have hBridge19 : (q11EdgeS004G016082F00LogP0 * (q11EdgeS004G016082F00LogY ^ 2)) = q11EdgeS004G016082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 0 q11EdgeS004G016082F00LogP0 q11EdgeS004G016082F00LogP1 q11EdgeS004G016082F00LogP0_exact hBridge19
theorem q11EdgeS004G016082F00LogP2_exact : (q11EdgeS004G016082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F00LogP2 := by
  have hBridge1 : q11EdgeS004G016082F00LogP2 = N3.frac (3880681627823529975286373664952263867450625) (1239423951725062314560295577075451071532298487041) := rfl
  have hBridge2 : q11EdgeS004G016082F00LogP1 = N3.frac (1969944574810045252225) (1113294189208343220552321) := rfl
  have hBridge3 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt4 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge8 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge10 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge9.trans hBridge8
  have hInt11 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1239423951725062314560295577075451071532298487041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1969944574810045252225 : Int) * (1969944574810045252225 : Int) * (1239423951725062314560295577075451071532298487041 : Int) = (3880681627823529975286373664952263867450625 : Int) * 1113294189208343220552321 * 1113294189208343220552321 := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogP1 * (q11EdgeS004G016082F00LogY ^ 2)) = N3.frac (3880681627823529975286373664952263867450625) (1239423951725062314560295577075451071532298487041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1239423951725062314560295577075451071532298487041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1239423951725062314560295577075451071532298487041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3880681627823529975286373664952263867450625 : Int) * 1239423951725062314560295577075451071532298487041 = (3880681627823529975286373664952263867450625 : Int) * 1239423951725062314560295577075451071532298487041 := rfl
  have hBridge19 : (q11EdgeS004G016082F00LogP1 * (q11EdgeS004G016082F00LogY ^ 2)) = q11EdgeS004G016082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 1 q11EdgeS004G016082F00LogP1 q11EdgeS004G016082F00LogP2 q11EdgeS004G016082F00LogP1_exact hBridge19
theorem q11EdgeS004G016082F00LogP3_exact : (q11EdgeS004G016082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F00LogP3 := by
  have hBridge1 : q11EdgeS004G016082F00LogP3 = N3.frac (7644727719295978032356980814029904746732468158752545495858890625) (1379843483421153978194951069837384299810645904057616716820040844680972161) := rfl
  have hBridge2 : q11EdgeS004G016082F00LogP2 = N3.frac (3880681627823529975286373664952263867450625) (1239423951725062314560295577075451071532298487041) := rfl
  have hBridge3 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt4 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge8 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge10 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge9.trans hBridge8
  have hInt11 : (1239423951725062314560295577075451071532298487041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1379843483421153978194951069837384299810645904057616716820040844680972161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3880681627823529975286373664952263867450625 : Int) * (1969944574810045252225 : Int) * (1379843483421153978194951069837384299810645904057616716820040844680972161 : Int) = (7644727719295978032356980814029904746732468158752545495858890625 : Int) * 1239423951725062314560295577075451071532298487041 * 1113294189208343220552321 := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogP2 * (q11EdgeS004G016082F00LogY ^ 2)) = N3.frac (7644727719295978032356980814029904746732468158752545495858890625) (1379843483421153978194951069837384299810645904057616716820040844680972161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1379843483421153978194951069837384299810645904057616716820040844680972161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1379843483421153978194951069837384299810645904057616716820040844680972161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7644727719295978032356980814029904746732468158752545495858890625 : Int) * 1379843483421153978194951069837384299810645904057616716820040844680972161 = (7644727719295978032356980814029904746732468158752545495858890625 : Int) * 1379843483421153978194951069837384299810645904057616716820040844680972161 := rfl
  have hBridge19 : (q11EdgeS004G016082F00LogP2 * (q11EdgeS004G016082F00LogY ^ 2)) = q11EdgeS004G016082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 2 q11EdgeS004G016082F00LogP2 q11EdgeS004G016082F00LogP3 q11EdgeS004G016082F00LogP2_exact hBridge19
theorem q11EdgeS004G016082F00LogP4_exact : (q11EdgeS004G016082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F00LogP4 := by
  have hBridge1 : q11EdgeS004G016082F00LogP4 = N3.frac (15059689896527082418433390310268983664302809888221974522508848113932021499336812890625) (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681) := rfl
  have hBridge2 : q11EdgeS004G016082F00LogP3 = N3.frac (7644727719295978032356980814029904746732468158752545495858890625) (1379843483421153978194951069837384299810645904057616716820040844680972161) := rfl
  have hBridge3 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt4 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge8 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge10 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge9.trans hBridge8
  have hInt11 : (1379843483421153978194951069837384299810645904057616716820040844680972161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7644727719295978032356980814029904746732468158752545495858890625 : Int) * (1969944574810045252225 : Int) * (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 : Int) = (15059689896527082418433390310268983664302809888221974522508848113932021499336812890625 : Int) * 1379843483421153978194951069837384299810645904057616716820040844680972161 * 1113294189208343220552321 := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogP3 * (q11EdgeS004G016082F00LogY ^ 2)) = N3.frac (15059689896527082418433390310268983664302809888221974522508848113932021499336812890625) (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15059689896527082418433390310268983664302809888221974522508848113932021499336812890625 : Int) * 1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 = (15059689896527082418433390310268983664302809888221974522508848113932021499336812890625 : Int) * 1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 := rfl
  have hBridge19 : (q11EdgeS004G016082F00LogP3 * (q11EdgeS004G016082F00LogY ^ 2)) = q11EdgeS004G016082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 3 q11EdgeS004G016082F00LogP3 q11EdgeS004G016082F00LogP4 q11EdgeS004G016082F00LogP3_exact hBridge19
theorem q11EdgeS004G016082F00LogP5_exact : (q11EdgeS004G016082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F00LogP5 := by
  have hBridge1 : q11EdgeS004G016082F00LogP5 = N3.frac (29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625) (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601) := rfl
  have hBridge2 : q11EdgeS004G016082F00LogP4 = N3.frac (15059689896527082418433390310268983664302809888221974522508848113932021499336812890625) (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681) := rfl
  have hBridge3 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt4 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge8 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge10 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge9.trans hBridge8
  have hInt11 : (1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15059689896527082418433390310268983664302809888221974522508848113932021499336812890625 : Int) * (1969944574810045252225 : Int) * (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 : Int) = (29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625 : Int) * 1536171732109769598792768103728894195962004976567645503811900719809100258475187821128137644935681 * 1113294189208343220552321 := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogP4 * (q11EdgeS004G016082F00LogY ^ 2)) = N3.frac (29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625) (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625 : Int) * 1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 = (29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625 : Int) * 1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 := rfl
  have hBridge19 : (q11EdgeS004G016082F00LogP4 * (q11EdgeS004G016082F00LogY ^ 2)) = q11EdgeS004G016082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 4 q11EdgeS004G016082F00LogP4 q11EdgeS004G016082F00LogP5 q11EdgeS004G016082F00LogP4_exact hBridge19
theorem q11EdgeS004G016082F00LogP6_exact : (q11EdgeS004G016082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F00LogP6 := by
  have hBridge1 : q11EdgeS004G016082F00LogP6 = N3.frac (58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625) (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921) := rfl
  have hBridge2 : q11EdgeS004G016082F00LogP5 = N3.frac (29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625) (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601) := rfl
  have hBridge3 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hInt4 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge8 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge10 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge9.trans hBridge8
  have hInt11 : (1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29666754409985177754906219451321799493231667712200999582863539617903723367714179044274385486963959462890625 : Int) * (1969944574810045252225 : Int) * (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 : Int) = (58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625 : Int) * 1710211062983922170454036844027120613779319700847522590487824783153900709675063152564762049118933378160139584621340265601 * 1113294189208343220552321 := rfl
  have hBridge15 : (q11EdgeS004G016082F00LogP5 * (q11EdgeS004G016082F00LogY ^ 2)) = N3.frac (58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625) (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625 : Int) * 1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 = (58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625 : Int) * 1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 := rfl
  have hBridge19 : (q11EdgeS004G016082F00LogP5 * (q11EdgeS004G016082F00LogY ^ 2)) = q11EdgeS004G016082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00LogY ^ 2) 5 q11EdgeS004G016082F00LogP5 q11EdgeS004G016082F00LogP6 q11EdgeS004G016082F00LogP5_exact hBridge19
def q11EdgeS004G016082F00LogPositive : QI := ⟨((2193813380423 : Rat) / 1099511627776), ((1096906690213 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082F00LogPositive_exact : logPos q11EdgeS004G016082F00LogArgument q11EdgeS004G016082F00LogK = q11EdgeS004G016082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082F00LogArgument q11EdgeS004G016082F00LogK q11EdgeS004G016082F00LogDown q11EdgeS004G016082F00LogUp q11EdgeS004G016082F00LogY q11EdgeS004G016082F00LogH0 q11EdgeS004G016082F00LogP6 q11EdgeS004G016082F00LogPositive
    q11EdgeS004G016082F00LogDown_exact q11EdgeS004G016082F00LogUp_exact q11EdgeS004G016082F00LogY_exact q11EdgeS004G016082F00LogH0_exact q11EdgeS004G016082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F00LogDown = N3.frac (505371756223) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082F00LogUp = N3.frac (1010743512447) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082F00LogY = N3.frac (-44384057665) (1055127570111) := rfl
  have hBridge7 : q11EdgeS004G016082F00LogH0 = N3.frac (131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052) (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277) := rfl
  have hBridge8 : q11EdgeS004G016082F00LogP6 = N3.frac (58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625) (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (505371756223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505371756222 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1055127570111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1055127570110 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-44384057665 : Int) * 1 < (0 : Int) * 1055127570111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44384057664 rfl
  have hBridge16 : q11EdgeS004G016082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082F00LogY) = N3.frac (44384057665) (1055127570111) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44384057665) (1055127570111))
  have hInt18 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-44384057665 : Int) * (131764006195044352939388634414938883476490008667503793558441247557120116142775543345591602082779623422900759268429971281052 : Int) * (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 : Int) = (-5848221249132265798094437399718250941671248216494838184904111879089759616212447089002444690381824909489011980942279059352505889863580 : Int) * 1055127570111 * 131686251849762007124960836990088287261007616965259239467562508302850354644979862747486677782157870118330748015843200451277 := rfl
  have hBridge22 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0) = N3.frac (-5848221249132265798094437399718250941671248216494838184904111879089759616212447089002444690381824909489011980942279059352505889863580) (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5848221249132265798094437399718250941671248216494838184904111879089759616212447089002444690381824909489011980942279059352505889863580 : Int) * (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 : Int) = (-11696442498264531596188874799436501883342496432989676369808223758179519232424894178004889380763649818978023961884558118705011779727160 : Int) * 1 * 138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) = N3.frac (-11696442498264531596188874799436501883342496432989676369808223758179519232424894178004889380763649818978023961884558118705011779727160) (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2008929170284557269025581428435737585707545121846194513828981570105166921844553352350870414944025180532499238053665837121946327902764870769637183988950071231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44384057665 : Int) * (58441861902172285897436583259969103806274841714757076177925540669721288840166655512299490042857053711371941066820661855712890625 : Int) * (2008929170284557269025581428435737585707545121846194513828981570105166921844553352350870414944025180532499238053665837121946327902764870769637183988950071231 : Int) = (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625 : Int) * 1055127570111 * 1903968038739824433481025347787418512913222111059828395443539228352202063583135187428703440228975439118781593690591442153568859757610852057009921 := rfl
  have hBridge32 : ((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) = N3.frac (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625) (2008929170284557269025581428435737585707545121846194513828981570105166921844553352350870414944025180532499238053665837121946327902764870769637183988950071231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1055127570111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-44384057665 : Int) * (-44384057665 : Int) * (1113294189208343220552321 : Int) = (1969944574810045252225 : Int) * 1055127570111 * 1055127570111 := rfl
  have hBridge37 : (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) = N3.frac (1969944574810045252225) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082F00LogY ^ 2) = (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogY) := pow_two q11EdgeS004G016082F00LogY
  have hBridge39 : (q11EdgeS004G016082F00LogY ^ 2) = N3.frac (1969944574810045252225) (1113294189208343220552321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1113294189208343220552321 - (1969944574810045252225 : Int) * 1) * (1113294189208343220552321 : Int) = (1111324244633533175300096 : Int) * 1 * 1113294189208343220552321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2)) = N3.frac (1111324244633533175300096) (1113294189208343220552321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2008929170284557269025581428435737585707545121846194513828981570105166921844553352350870414944025180532499238053665837121946327902764870769637183988950071231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1113294189208343220552321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2005374423337576571421875506851117931022862920872606234400933137000165722684882727456300013167116019098987080045894030651896104549006792165803207550887264256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1111324244633533175300096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625 : Int) * 1113294189208343220552321 * (2005374423337576571421875506851117931022862920872606234400933137000165722684882727456300013167116019098987080045894030651896104549006792165803207550887264256 : Int) = (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625 : Int) * 2008929170284557269025581428435737585707545121846194513828981570105166921844553352350870414944025180532499238053665837121946327902764870769637183988950071231 * (1111324244633533175300096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))) = N3.frac (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625) (2005374423337576571421875506851117931022862920872606234400933137000165722684882727456300013167116019098987080045894030651896104549006792165803207550887264256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2005374423337576571421875506851117931022862920872606234400933137000165722684882727456300013167116019098987080045894030651896104549006792165803207550887264256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625 : Int) * (1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 : Int) = (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625 : Int) * 1 * 2005374423337576571421875506851117931022862920872606234400933137000165722684882727456300013167116019098987080045894030651896104549006792165803207550887264256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2)))) = N3.frac (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625) (1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G016082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G016082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1010743512447 : Int) * 549755813888 - (505371756223 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G016082F00LogUp - q11EdgeS004G016082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1010743512446 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (505371756223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1010743512446 : Int) = (1 : Int) * 1099511627776 * (505371756223 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082F00LogUp - q11EdgeS004G016082F00LogDown) / q11EdgeS004G016082F00LogDown) = N3.frac (1) (1010743512446) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (77206915298496697999742207013768040344380222453595340024435925774506380323367985007067550506933966735311002581766920180098000025136761498383423490709159673856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11696442498264531596188874799436501883342496432989676369808223758179519232424894178004889380763649818978023961884558118705011779727160 : Int) * 1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 - (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625 : Int) * 138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747) * (77206915298496697999742207013768040344380222453595340024435925774506380323367985007067550506933966735311002581766920180098000025136761498383423490709159673856 : Int) = (-6499270062141693321623912024968047458207536137172312287259395847694087935065028564102171199018503626001994381579187281579527211300391283182310994946518481805 : Int) * 138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 * 1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) = N3.frac (-6499270062141693321623912024968047458207536137172312287259395847694087935065028564102171199018503626001994381579187281579527211300391283182310994946518481805) (77206915298496697999742207013768040344380222453595340024435925774506380323367985007067550506933966735311002581766920180098000025136761498383423490709159673856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (77206915298496697999742207013768040344380222453595340024435925774506380323367985007067550506933966735311002581766920180098000025136761498383423490709159673856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (36815126084564541816588500506290455028715239741132421505182230841878118669208519462140822652308448188453198710330448236512184155052548169318877930979328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6499270062141693321623912024968047458207536137172312287259395847694087935065028564102171199018503626001994381579187281579527211300391283182310994946518481805 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 77206915298496697999742207013768040344380222453595340024435925774506380323367985007067550506933966735311002581766920180098000025136761498383423490709159673856) * (36815126084564541816588500506290455028715239741132421505182230841878118669208519462140822652308448188453198710330448236512184155052548169318877930979328000000000000000000000 : Int) = (73455809075598139896260011653898207109436532390772690203952066449378704405057646592864125991893202944592540182479337301204885101485434878350761291459478396382655283565554703 : Int) * 77206915298496697999742207013768040344380222453595340024435925774506380323367985007067550506933966735311002581766920180098000025136761498383423490709159673856 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) + ((q11EdgeS004G016082F00LogK : Rat) * L2.lo)) = N3.frac (73455809075598139896260011653898207109436532390772690203952066449378704405057646592864125991893202944592540182479337301204885101485434878350761291459478396382655283565554703) (36815126084564541816588500506290455028715239741132421505182230841878118669208519462140822652308448188453198710330448236512184155052548169318877930979328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11696442498264531596188874799436501883342496432989676369808223758179519232424894178004889380763649818978023961884558118705011779727160 : Int) * 1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 + (2593886968715981326036691587091042389456073563506525550547844997161212403360077806468090682812260793277534498572749874017426847183837890625 : Int) * 138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747) * (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 : Int) = (-2166423354047230974055106280902307749519010575050594770341355689229717716898966333758487027188840476638676409497008372279738143698970228166192176211827775185 : Int) * 138945794931264565611406197069388621529068722526016601242601098789590757191812204645281906700632244088149458193373670622937399656981747 * 1002687211668788285710937753425558965511431460436303117200466568500082861342441363728150006583558009549493540022947015325948052274503396082901603775443632128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) = N3.frac (-2166423354047230974055106280902307749519010575050594770341355689229717716898966333758487027188840476638676409497008372279738143698970228166192176211827775185) (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1010743512446 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2166423354047230974055106280902307749519010575050594770341355689229717716898966333758487027188840476638676409497008372279738143698970228166192176211827775185 : Int) * 1010743512446 + (1 : Int) * 25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952) * (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 : Int) = (-2166423354021768887862188782140723286116994354370834912140364123939475810497901480964344724557367620319540889459389545011443352905029232796292732097312741073 : Int) * 25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 * 1010743512446 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) + ((q11EdgeS004G016082F00LogUp - q11EdgeS004G016082F00LogDown) / q11EdgeS004G016082F00LogDown)) = N3.frac (-2166423354021768887862188782140723286116994354370834912140364123939475810497901480964344724557367620319540889459389545011443352905029232796292732097312741073) (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12271708694854847272196166835430151676238413247044140501727410280626039556402839820713607550769482729484399570110149412170728051684182723106292643659776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2166423354021768887862188782140723286116994354370834912140364123939475810497901480964344724557367620319540889459389545011443352905029232796292732097312741073 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952) * (12271708694854847272196166835430151676238413247044140501727410280626039556402839820713607550769482729484399570110149412170728051684182723106292643659776000000000000000000000 : Int) = (24485269691878187964437872947762378141057463085091088688925095908114734526335411956477299327606728722528252473432020779712606646328129302873100049120079450768125623657257979 : Int) * 25735638432832232666580735671256013448126740817865113341478641924835460107789328335689183502311322245103667527255640060032666675045587166127807830236386557952 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) + ((q11EdgeS004G016082F00LogUp - q11EdgeS004G016082F00LogDown) / q11EdgeS004G016082F00LogDown)) + ((q11EdgeS004G016082F00LogK : Rat) * L2.hi)) = N3.frac (24485269691878187964437872947762378141057463085091088688925095908114734526335411956477299327606728722528252473432020779712606646328129302873100049120079450768125623657257979) (12271708694854847272196166835430151676238413247044140501727410280626039556402839820713607550769482729484399570110149412170728051684182723106292643659776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (36815126084564541816588500506290455028715239741132421505182230841878118669208519462140822652308448188453198710330448236512184155052548169318877930979328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2193813380423 : Int) * 36815126084564541816588500506290455028715239741132421505182230841878118669208519462140822652308448188453198710330448236512184155052548169318877930979328000000000000000000000 ≤ (73455809075598139896260011653898207109436532390772690203952066449378704405057646592864125991893202944592540182479337301204885101485434878350761291459478396382655283565554703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36482993602453634860637512259897867988840468186374354182331272422986449325631604015116644767397774867159614405924287594372784117202322670371423737703717006249912699902230528 rfl
  have hInt115 : (73455809075598139896260011653898207109436532390772690203952066449378704405057646592864125991893202944592540182479337301204885101485434878350761291459478396382655283565554703 : Int) * 1099511627776 < ((2193813380423 : Int)+1) * 36815126084564541816588500506290455028715239741132421505182230841878118669208519462140822652308448188453198710330448236512184155052548169318877930979328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332132482110906955950988246392587039874771554758067322850958418891669343576915447024177884910673321293584304406160642139400037850225498947454193275610993750087300097769471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) + ((q11EdgeS004G016082F00LogK : Rat) * L2.lo))) = N3.frac (2193813380423) 1099511627776 := root129_rdn_cert (2193813380423 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12271708694854847272196166835430151676238413247044140501727410280626039556402839820713607550769482729484399570110149412170728051684182723106292643659776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2193813380426 : Int)-1) * 12271708694854847272196166835430151676238413247044140501727410280626039556402839820713607550769482729484399570110149412170728051684182723106292643659776000000000000000000000 < (24485269691878187964437872947762378141057463085091088688925095908114734526335411956477299327606728722528252473432020779712606646328129302873100049120079450768125623657257979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967116574614806654992098907858660905527208308748406047038961909275660268367933738860875378665481007175689266773306873586768937808727394760983242225058003846894807054024703 rfl
  have hInt119 : (24485269691878187964437872947762378141057463085091088688925095908114734526335411956477299327606728722528252473432020779712606646328129302873100049120079450768125623657257979 : Int) * 1099511627776 ≤ (2193813380426 : Int) * 12271708694854847272196166835430151676238413247044140501727410280626039556402839820713607550769482729484399570110149412170728051684182723106292643659776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11304592120240040617204067927571490770711204938295734454688448371350379288034906081852732172104001722308710303336842538583959113875455328345309401434717996153105192945975296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) + ((q11EdgeS004G016082F00LogUp - q11EdgeS004G016082F00LogDown) / q11EdgeS004G016082F00LogDown)) + ((q11EdgeS004G016082F00LogK : Rat) * L2.hi))) = N3.frac (2193813380426) 1099511627776 := root129_rup_cert (2193813380426 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082F00LogPositive.lo = N3.frac (2193813380423) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G016082F00LogPositive.hi = N3.frac (1096906690213) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2193813380423 : Int) * 1099511627776 = (2193813380423 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) + ((q11EdgeS004G016082F00LogK : Rat) * L2.lo))) = q11EdgeS004G016082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2193813380426 : Int) * 549755813888 = (1096906690213 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082F00LogY * q11EdgeS004G016082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F00LogY) * q11EdgeS004G016082F00LogP6) / ((1 : Rat) - (q11EdgeS004G016082F00LogY ^ 2))))) + ((q11EdgeS004G016082F00LogUp - q11EdgeS004G016082F00LogDown) / q11EdgeS004G016082F00LogDown)) + ((q11EdgeS004G016082F00LogK : Rat) * L2.hi))) = q11EdgeS004G016082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082F00LogValue : QI := ⟨((2193813380423 : Rat) / 1099511627776), ((1096906690213 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082F00LogValue_exact : logI q11EdgeS004G016082F00LogArgument = q11EdgeS004G016082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082F00LogArgument q11EdgeS004G016082F00LogK q11EdgeS004G016082F00LogPositive q11EdgeS004G016082F00LogValue q11EdgeS004G016082F00LogK_exact q11EdgeS004G016082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F00LogArgument = N3.frac (213710023637822459093593781403981) (29059876846670990964320814062500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt7 : (0 : Int) * 29059876846670990964320814062500 < (213710023637822459093593781403981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213710023637822459093593781403980 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F00LogPositive.lo = N3.frac (2193813380423) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082F00LogPositive.hi = N3.frac (1096906690213) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G016082F00LogValue.lo = N3.frac (2193813380423) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082F00LogValue.hi = N3.frac (1096906690213) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2193813380423 : Int) * 1099511627776 = (2193813380423 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082F00LogPositive.lo = q11EdgeS004G016082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1096906690213 : Int) * 549755813888 = (1096906690213 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G016082F00LogPositive.hi = q11EdgeS004G016082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082F00AtanMagnitude : Rat := ((4692164373491522 : Rat) / 1314972119140625)
def q11EdgeS004G016082F00AtanReduced : Rat := ((1314972119140625 : Rat) / 4692164373491522)
def q11EdgeS004G016082F00AtanRatio : Rat := ((567724103070978 : Rat) / 20083629613106713)
def q11EdgeS004G016082F00AtanDown : Rat := ((15540499021 : Rat) / 549755813888)
def q11EdgeS004G016082F00AtanUp : Rat := ((31080998043 : Rat) / 1099511627776)
def q11EdgeS004G016082F00AtanIndex : Nat := 1
theorem q11EdgeS004G016082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082F00AtanArgument = q11EdgeS004G016082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082F00AtanArgument = N3.frac (4692164373491522) (1314972119140625) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt5 : (0 : Int) * 1314972119140625 ≤ (4692164373491522 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4692164373491522 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082F00AtanMagnitude = N3.frac (4692164373491522) (1314972119140625) := rfl
  have hInt8 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4692164373491522 : Int) * 1314972119140625 = (4692164373491522 : Int) * 1314972119140625 := rfl
  have hBridge11 : q11EdgeS004G016082F00AtanArgument = q11EdgeS004G016082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082F00AtanMagnitude = q11EdgeS004G016082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G016082F00AtanMagnitude = N3.frac (4692164373491522) (1314972119140625) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt5 : (1 : Int) * 1314972119140625 < (4692164373491522 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3377192254350896 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4692164373491522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4692164373491522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1314972119140625 * (4692164373491522 : Int) = (1314972119140625 : Int) * 1 * (4692164373491522 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082F00AtanMagnitude) = N3.frac (1314972119140625) (4692164373491522) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082F00AtanReduced = N3.frac (1314972119140625) (4692164373491522) := rfl
  have hInt14 : (4692164373491522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4692164373491522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1314972119140625 : Int) * 4692164373491522 = (1314972119140625 : Int) * 4692164373491522 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082F00AtanMagnitude) = q11EdgeS004G016082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082F00AtanIndex_exact : atIdx q11EdgeS004G016082F00AtanReduced = q11EdgeS004G016082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G016082F00AtanReduced = N3.frac (1314972119140625) (4692164373491522) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4692164373491522 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4692164373491521 rfl
  have hInt12 : (1 : Int) * 4692164373491522 ≤ (1314972119140625 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5827612579633478 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4692164373491522 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4692164373491521 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1314972119140625 : Int) * 8 < (3 : Int) * 4692164373491522 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3556716167349565 rfl
  have hBridge25 : q11EdgeS004G016082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G016082F00AtanIndex]
theorem q11EdgeS004G016082F00AtanRatio_exact : (q11EdgeS004G016082F00AtanReduced - (q11EdgeS004G016082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082F00AtanReduced * ((q11EdgeS004G016082F00AtanIndex : Rat) / 4)) = q11EdgeS004G016082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G016082F00AtanReduced = N3.frac (1314972119140625) (4692164373491522) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G016082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G016082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4692164373491522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9384328746983044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1314972119140625 : Int) * 4 - (1 : Int) * 4692164373491522) * (9384328746983044 : Int) = (283862051535489 : Int) * 4692164373491522 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082F00AtanReduced - ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (283862051535489) (9384328746983044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4692164373491522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18768657493966088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1314972119140625 : Int) * (1 : Int) * (18768657493966088 : Int) = (1314972119140625 : Int) * 4692164373491522 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082F00AtanReduced * ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1314972119140625) (18768657493966088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18768657493966088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18768657493966088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 18768657493966088 + (1314972119140625 : Int) * 1) * (18768657493966088 : Int) = (20083629613106713 : Int) * 1 * 18768657493966088 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082F00AtanReduced * ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20083629613106713) (18768657493966088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9384328746983044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18768657493966088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20083629613106713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20083629613106713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (283862051535489 : Int) * 18768657493966088 * (20083629613106713 : Int) = (567724103070978 : Int) * 9384328746983044 * (20083629613106713 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082F00AtanReduced - ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F00AtanReduced * ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (567724103070978) (20083629613106713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082F00AtanRatio = N3.frac (567724103070978) (20083629613106713) := rfl
  have hInt35 : (20083629613106713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20083629613106713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (567724103070978 : Int) * 20083629613106713 = (567724103070978 : Int) * 20083629613106713 := rfl
  have hBridge38 : ((q11EdgeS004G016082F00AtanReduced - ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F00AtanReduced * ((q11EdgeS004G016082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082F00AtanDown_exact : rdn q11EdgeS004G016082F00AtanRatio = q11EdgeS004G016082F00AtanDown := by
  have hBridge1 : q11EdgeS004G016082F00AtanRatio = N3.frac (567724103070978) (20083629613106713) := rfl
  have hInt2 : 0 < (20083629613106713 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31080998042 : Int) * 20083629613106713 ≤ (567724103070978 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14017656954228982 rfl
  have hInt4 : (567724103070978 : Int) * 1099511627776 < ((31080998042 : Int)+1) * 20083629613106713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6065972658877730 rfl
  have hBridge5 : (rdn q11EdgeS004G016082F00AtanRatio) = N3.frac (31080998042) 1099511627776 := root129_rdn_cert (31080998042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31080998042 : Int) * 549755813888 = (15540499021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082F00AtanRatio) = q11EdgeS004G016082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082F00AtanUp_exact : rup q11EdgeS004G016082F00AtanRatio = q11EdgeS004G016082F00AtanUp := by
  have hBridge1 : q11EdgeS004G016082F00AtanRatio = N3.frac (567724103070978) (20083629613106713) := rfl
  have hInt2 : 0 < (20083629613106713 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31080998043 : Int)-1) * 20083629613106713 < (567724103070978 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14017656954228981 rfl
  have hInt4 : (567724103070978 : Int) * 1099511627776 ≤ (31080998043 : Int) * 20083629613106713 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6065972658877731 rfl
  have hBridge5 : (rup q11EdgeS004G016082F00AtanRatio) = N3.frac (31080998043) 1099511627776 := root129_rup_cert (31080998043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F00AtanUp = N3.frac (31080998043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31080998043 : Int) * 1099511627776 = (31080998043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082F00AtanRatio) = q11EdgeS004G016082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082F00AtanH0 : Rat := ((8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G016082F00AtanH1 : Rat := ((9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G016082F00AtanH2 : Rat := ((19120727861651432349896129471552982950521320100721851211977468687718141917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G016082F00AtanH3 : Rat := ((9037424745024893500557971877674139673010417981359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G016082F00AtanH4 : Rat := ((3322372439951834912816015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G016082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F00AtanP1 : Rat := ((241507109821701958441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G016082F00AtanP2 : Rat := ((58325684094431610560642222643774891150481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G016082F00AtanP3 : Rat := ((14086067394019790112520110354449943149647335024920837339160121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G016082F00AtanP4 : Rat := ((3401885425083432563259491303033713487534643216789401508093718893377659767786531361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G016082F00AtanP5 : Rat := ((821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G016082F00AtanP6 : Rat := ((198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G016082F00AtanH6_exact : hsum (-q11EdgeS004G016082F00AtanDown ^ 2) 6 0 = q11EdgeS004G016082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge8 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (-241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082F00AtanH5_exact : hsum (-q11EdgeS004G016082F00AtanDown ^ 2) 5 1 = q11EdgeS004G016082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge8 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (-241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-241507109821701958441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH6)) = q11EdgeS004G016082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F00AtanDown ^ 2) 5 0 q11EdgeS004G016082F00AtanH6 q11EdgeS004G016082F00AtanH5 q11EdgeS004G016082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3898b1072398276c : q11EdgeS004G016082F00AtanH4 = N3.frac (3322372439951834912816015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanH4_exact : hsum (-q11EdgeS004G016082F00AtanDown ^ 2) 4 2 = q11EdgeS004G016082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge8 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (-241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F00AtanH4 = N3.frac (3322372439951834912816015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3898b1072398276c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-241507109821701958441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-241507109821701958441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH5) = N3.frac (-241507109821701958441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-241507109821701958441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322372439951834912816015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH5)) = N3.frac (3322372439951834912816015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322372439951834912816015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322372439951834912816015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH5)) = q11EdgeS004G016082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F00AtanDown ^ 2) 4 1 q11EdgeS004G016082F00AtanH5 q11EdgeS004G016082F00AtanH4 q11EdgeS004G016082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0599977b1c8a8a6f : q11EdgeS004G016082F00AtanH3 = N3.frac (9037424745024893500557971877674139673010417981359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanH3_exact : hsum (-q11EdgeS004G016082F00AtanDown ^ 2) 3 3 = q11EdgeS004G016082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge8 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (-241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F00AtanH3 = N3.frac (9037424745024893500557971877674139673010417981359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0599977b1c8a8a6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F00AtanH4 = N3.frac (3322372439951834912816015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3898b1072398276c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-241507109821701958441 : Int) * (3322372439951834912816015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-802376565724043689618289251123073015809232615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH4) = N3.frac (-802376565724043689618289251123073015809232615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-802376565724043689618289251123073015809232615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037424745024893500557971877674139673010417981359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH4)) = N3.frac (9037424745024893500557971877674139673010417981359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037424745024893500557971877674139673010417981359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037424745024893500557971877674139673010417981359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH4)) = q11EdgeS004G016082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F00AtanDown ^ 2) 3 2 q11EdgeS004G016082F00AtanH4 q11EdgeS004G016082F00AtanH3 q11EdgeS004G016082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_08270b12275575a2 : q11EdgeS004G016082F00AtanH2 = N3.frac (19120727861651432349896129471552982950521320100721851211977468687718141917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanH2_exact : hsum (-q11EdgeS004G016082F00AtanDown ^ 2) 2 4 = q11EdgeS004G016082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge8 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (-241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F00AtanH2 = N3.frac (19120727861651432349896129471552982950521320100721851211977468687718141917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_08270b12275575a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F00AtanH3 = N3.frac (9037424745024893500557971877674139673010417981359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0599977b1c8a8a6f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-241507109821701958441 : Int) * (9037424745024893500557971877674139673010417981359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2182602330402093774602755735786320734630794026892063786609692130701319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH3) = N3.frac (-2182602330402093774602755735786320734630794026892063786609692130701319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2182602330402093774602755735786320734630794026892063786609692130701319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19120727861651432349896129471552982950521320100721851211977468687718141917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH3)) = N3.frac (19120727861651432349896129471552982950521320100721851211977468687718141917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19120727861651432349896129471552982950521320100721851211977468687718141917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19120727861651432349896129471552982950521320100721851211977468687718141917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH3)) = q11EdgeS004G016082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F00AtanDown ^ 2) 2 3 q11EdgeS004G016082F00AtanH3 q11EdgeS004G016082F00AtanH2 q11EdgeS004G016082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a9f8f222c91136f0 : q11EdgeS004G016082F00AtanH1 = N3.frac (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanH1_exact : hsum (-q11EdgeS004G016082F00AtanDown ^ 2) 1 5 = q11EdgeS004G016082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge8 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (-241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F00AtanH1 = N3.frac (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a9f8f222c91136f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F00AtanH2 = N3.frac (19120727861651432349896129471552982950521320100721851211977468687718141917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_08270b12275575a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-241507109821701958441 : Int) * (19120727861651432349896129471552982950521320100721851211977468687718141917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4617791723554728923268866741366931002407478548527774428020629154593727718290139409604474071397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH2) = N3.frac (-4617791723554728923268866741366931002407478548527774428020629154593727718290139409604474071397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4617791723554728923268866741366931002407478548527774428020629154593727718290139409604474071397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH2)) = N3.frac (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH2)) = q11EdgeS004G016082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F00AtanDown ^ 2) 1 4 q11EdgeS004G016082F00AtanH2 q11EdgeS004G016082F00AtanH1 q11EdgeS004G016082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eac8c7bea1129692 : q11EdgeS004G016082F00AtanH0 = N3.frac (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanH0_exact : hsum (-q11EdgeS004G016082F00AtanDown ^ 2) 0 6 = q11EdgeS004G016082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge8 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (-241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F00AtanH0 = N3.frac (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eac8c7bea1129692
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F00AtanH1 = N3.frac (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a9f8f222c91136f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-241507109821701958441 : Int) * (9632354967997738806882395471640792023552763315677776714981483499887061675706084217139306504099483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2326282209097846359389914491425510216691196458748271245172464914589918548713197514236486796792611240663761376195586003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH1) = N3.frac (-2326282209097846359389914491425510216691196458748271245172464914589918548713197514236486796792611240663761376195586003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2326282209097846359389914491425510216691196458748271245172464914589918548713197514236486796792611240663761376195586003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH1)) = N3.frac (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F00AtanDown ^ 2)) * q11EdgeS004G016082F00AtanH1)) = q11EdgeS004G016082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F00AtanDown ^ 2) 0 5 q11EdgeS004G016082F00AtanH1 q11EdgeS004G016082F00AtanH0 q11EdgeS004G016082F00AtanH1_exact hBridge33
theorem q11EdgeS004G016082F00AtanP0_exact : (q11EdgeS004G016082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5502587c3a5c621 : q11EdgeS004G016082F00AtanP1 = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanP1_exact : (q11EdgeS004G016082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G016082F00AtanP1 = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5502587c3a5c621
  have hBridge2 : q11EdgeS004G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge10 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (241507109821701958441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00AtanP0 * (q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241507109821701958441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (241507109821701958441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F00AtanP0 * (q11EdgeS004G016082F00AtanDown ^ 2)) = q11EdgeS004G016082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00AtanDown ^ 2) 0 q11EdgeS004G016082F00AtanP0 q11EdgeS004G016082F00AtanP1 q11EdgeS004G016082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_747608c642df6739 : q11EdgeS004G016082F00AtanP2 = N3.frac (58325684094431610560642222643774891150481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanP2_exact : (q11EdgeS004G016082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G016082F00AtanP2 = N3.frac (58325684094431610560642222643774891150481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_747608c642df6739
  have hBridge2 : q11EdgeS004G016082F00AtanP1 = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5502587c3a5c621
  have hBridge3 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge10 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241507109821701958441 : Int) * (241507109821701958441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (58325684094431610560642222643774891150481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00AtanP1 * (q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (58325684094431610560642222643774891150481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58325684094431610560642222643774891150481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (58325684094431610560642222643774891150481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F00AtanP1 * (q11EdgeS004G016082F00AtanDown ^ 2)) = q11EdgeS004G016082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00AtanDown ^ 2) 1 q11EdgeS004G016082F00AtanP1 q11EdgeS004G016082F00AtanP2 q11EdgeS004G016082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95ee85d79829682e : q11EdgeS004G016082F00AtanP3 = N3.frac (14086067394019790112520110354449943149647335024920837339160121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanP3_exact : (q11EdgeS004G016082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G016082F00AtanP3 = N3.frac (14086067394019790112520110354449943149647335024920837339160121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_95ee85d79829682e
  have hBridge2 : q11EdgeS004G016082F00AtanP2 = N3.frac (58325684094431610560642222643774891150481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_747608c642df6739
  have hBridge3 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge10 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58325684094431610560642222643774891150481 : Int) * (241507109821701958441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (14086067394019790112520110354449943149647335024920837339160121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00AtanP2 * (q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (14086067394019790112520110354449943149647335024920837339160121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14086067394019790112520110354449943149647335024920837339160121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (14086067394019790112520110354449943149647335024920837339160121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F00AtanP2 * (q11EdgeS004G016082F00AtanDown ^ 2)) = q11EdgeS004G016082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00AtanDown ^ 2) 2 q11EdgeS004G016082F00AtanP2 q11EdgeS004G016082F00AtanP3 q11EdgeS004G016082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2590da0f328823e8 : q11EdgeS004G016082F00AtanP4 = N3.frac (3401885425083432563259491303033713487534643216789401508093718893377659767786531361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanP4_exact : (q11EdgeS004G016082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G016082F00AtanP4 = N3.frac (3401885425083432563259491303033713487534643216789401508093718893377659767786531361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2590da0f328823e8
  have hBridge2 : q11EdgeS004G016082F00AtanP3 = N3.frac (14086067394019790112520110354449943149647335024920837339160121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_95ee85d79829682e
  have hBridge3 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge10 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14086067394019790112520110354449943149647335024920837339160121 : Int) * (241507109821701958441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3401885425083432563259491303033713487534643216789401508093718893377659767786531361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00AtanP3 * (q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (3401885425083432563259491303033713487534643216789401508093718893377659767786531361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3401885425083432563259491303033713487534643216789401508093718893377659767786531361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3401885425083432563259491303033713487534643216789401508093718893377659767786531361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F00AtanP3 * (q11EdgeS004G016082F00AtanDown ^ 2)) = q11EdgeS004G016082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00AtanDown ^ 2) 3 q11EdgeS004G016082F00AtanP3 q11EdgeS004G016082F00AtanP4 q11EdgeS004G016082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b2e9a41d615411d : q11EdgeS004G016082F00AtanP5 = N3.frac (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanP5_exact : (q11EdgeS004G016082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G016082F00AtanP5 = N3.frac (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1b2e9a41d615411d
  have hBridge2 : q11EdgeS004G016082F00AtanP4 = N3.frac (3401885425083432563259491303033713487534643216789401508093718893377659767786531361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2590da0f328823e8
  have hBridge3 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge10 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3401885425083432563259491303033713487534643216789401508093718893377659767786531361 : Int) * (241507109821701958441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00AtanP4 * (q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F00AtanP4 * (q11EdgeS004G016082F00AtanDown ^ 2)) = q11EdgeS004G016082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00AtanDown ^ 2) 4 q11EdgeS004G016082F00AtanP4 q11EdgeS004G016082F00AtanP5 q11EdgeS004G016082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cce49a467ec6e611 : q11EdgeS004G016082F00AtanP6 = N3.frac (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanP6_exact : (q11EdgeS004G016082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G016082F00AtanP6 = N3.frac (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cce49a467ec6e611
  have hBridge2 : q11EdgeS004G016082F00AtanP5 = N3.frac (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1b2e9a41d615411d
  have hBridge3 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15540499021 : Int) * (15540499021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (241507109821701958441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F00AtanDown ^ 2) = (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanDown) := pow_two q11EdgeS004G016082F00AtanDown
  have hBridge10 : (q11EdgeS004G016082F00AtanDown ^ 2) = N3.frac (241507109821701958441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (821579516956471798332209684459391700093008597989361192130001502451205582963082814760511451955965168201 : Int) * (241507109821701958441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F00AtanP5 * (q11EdgeS004G016082F00AtanDown ^ 2)) = N3.frac (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F00AtanP5 * (q11EdgeS004G016082F00AtanDown ^ 2)) = q11EdgeS004G016082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F00AtanDown ^ 2) 5 q11EdgeS004G016082F00AtanP5 q11EdgeS004G016082F00AtanP6 q11EdgeS004G016082F00AtanP5_exact hBridge19
def q11EdgeS004G016082F00AtanSeries : QI := ⟨((533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019 : Rat) / (45045 * 2 ^ 507)), ((533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G016082F00AtanShifted : QI := ⟨((491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G016082F00AtanPositive : QI := ⟨((2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G016082F00AtanValue : QI := ⟨((713339607119 : Rat) / 549755813888), ((44583725445 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_a1cb1019a0bb17af : q11EdgeS004G016082F00AtanSeries.lo = N3.frac (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8f7ec1807ec53f6 : q11EdgeS004G016082F00AtanSeries.hi = N3.frac (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanSeries_exact : atser q11EdgeS004G016082F00AtanRatio = q11EdgeS004G016082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082F00AtanRatio q11EdgeS004G016082F00AtanDown q11EdgeS004G016082F00AtanUp q11EdgeS004G016082F00AtanH0 q11EdgeS004G016082F00AtanP6 q11EdgeS004G016082F00AtanSeries
    q11EdgeS004G016082F00AtanDown_exact q11EdgeS004G016082F00AtanUp_exact q11EdgeS004G016082F00AtanH0_exact q11EdgeS004G016082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F00AtanDown = N3.frac (15540499021) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082F00AtanUp = N3.frac (31080998043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082F00AtanH0 = N3.frac (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eac8c7bea1129692
  have hBridge7 : q11EdgeS004G016082F00AtanP6 = N3.frac (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cce49a467ec6e611
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15540499021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15540499021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G016082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15540499021 : Int) * (8735462611903341863755610018116422287197791784159669181839041080410941341498508227672991197886486281264614061754243930157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (135753448168265987180322372869796052818219864055095182228053488889705016195245993785112564818896557323122665468634661339200050876297 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanH0) = N3.frac (135753448168265987180322372869796052818219864055095182228053488889705016195245993785112564818896557323122665468634661339200050876297) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15540499021 : Int) * (198417294628867480953386626914751812639406339914519521087819961478391784742501873882671900814860625539947299712141676734641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3083503772929383646094841022203192794780669651462783841150654966379205243445293108164328143477550653454998607568131309107986937286461 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanP6) = N3.frac (3083503772929383646094841022203192794780669651462783841150654966379205243445293108164328143477550653454998607568131309107986937286461) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3083503772929383646094841022203192794780669651462783841150654966379205243445293108164328143477550653454998607568131309107986937286461 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3083503772929383646094841022203192794780669651462783841150654966379205243445293108164328143477550653454998607568131309107986937286461 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanP6) / (13 : Rat)) = N3.frac (3083503772929383646094841022203192794780669651462783841150654966379205243445293108164328143477550653454998607568131309107986937286461) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((135753448168265987180322372869796052818219864055095182228053488889705016195245993785112564818896557323122665468634661339200050876297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3083503772929383646094841022203192794780669651462783841150654966379205243445293108164328143477550653454998607568131309107986937286461 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanH0) - ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanP6) / (13 : Rat))) = N3.frac (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((135753448168265987180322372869796052818219864055095182228053488889705016195245993785112564818896557323122665468634661339200050876297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3083503772929383646094841022203192794780669651462783841150654966379205243445293108164328143477550653454998607568131309107986937286461 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (533376507925082374072913829928016403536113963581704346918415086500980562924206890301926569380734477530013452857466085806987587388395522840212768090665795749 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanH0) + ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanP6) / (13 : Rat))) = N3.frac (533376507925082374072913829928016403536113963581704346918415086500980562924206890301926569380734477530013452857466085806987587388395522840212768090665795749) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31080998043 : Int) * 549755813888 - (15540499021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G016082F00AtanUp - q11EdgeS004G016082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((533376507925082374072913829928016403536113963581704346918415086500980562924206890301926569380734477530013452857466085806987587388395522840212768090665795749 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanH0) + ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F00AtanUp - q11EdgeS004G016082F00AtanDown)) = N3.frac (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G016082F00AtanSeries.lo = N3.frac (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1cb1019a0bb17af
  have hBridge52 : q11EdgeS004G016082F00AtanSeries.hi = N3.frac (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8f7ec1807ec53f6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanH0) - ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanP6) / (13 : Rat))) = q11EdgeS004G016082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanH0) + ((q11EdgeS004G016082F00AtanDown * q11EdgeS004G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F00AtanUp - q11EdgeS004G016082F00AtanDown)) = q11EdgeS004G016082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6c2383764a1a0a2d : q11EdgeS004G016082F00AtanShifted.lo = N3.frac (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a94ba1fdf3021b03 : q11EdgeS004G016082F00AtanShifted.hi = N3.frac (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanShifted_exact : atanS q11EdgeS004G016082F00AtanReduced = q11EdgeS004G016082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082F00AtanReduced q11EdgeS004G016082F00AtanRatio q11EdgeS004G016082F00AtanIndex q11EdgeS004G016082F00AtanSeries q11EdgeS004G016082F00AtanShifted
    q11EdgeS004G016082F00AtanIndex_exact q11EdgeS004G016082F00AtanRatio_exact q11EdgeS004G016082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082F00AtanSeries.lo = N3.frac (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1cb1019a0bb17af
  have hBridge9 : q11EdgeS004G016082F00AtanSeries.hi = N3.frac (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8f7ec1807ec53f6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (533376507925082374051545148781615774868676715297836220850585045816343470905032851384918677043658596290434658823166659778544447037948372868094418615270621019 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G016082F00AtanSeries.lo) = N3.frac (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (533376507942247799298619868754015432737289888415987257481933595471982848720877406656313329922521487834273095904450265996485116847419626119567448365521977509 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G016082F00AtanSeries.hi) = N3.frac (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082F00AtanShifted.lo = N3.frac (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c2383764a1a0a2d
  have hBridge21 : q11EdgeS004G016082F00AtanShifted.hi = N3.frac (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a94ba1fdf3021b03
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G016082F00AtanSeries.lo) = q11EdgeS004G016082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G016082F00AtanSeries.hi) = q11EdgeS004G016082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8fb3c0b6c8269a56 : q11EdgeS004G016082F00AtanPositive.lo = N3.frac (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00d5ecb758c2f7d8 : q11EdgeS004G016082F00AtanPositive.hi = N3.frac (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F00AtanPositive_exact : atanP q11EdgeS004G016082F00AtanMagnitude = q11EdgeS004G016082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082F00AtanMagnitude q11EdgeS004G016082F00AtanReduced q11EdgeS004G016082F00AtanShifted q11EdgeS004G016082F00AtanPositive
    q11EdgeS004G016082F00AtanReduced_exact q11EdgeS004G016082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F00AtanMagnitude = N3.frac (4692164373491522) (1314972119140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt7 : (1 : Int) * 1314972119140625 < (4692164373491522 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3377192254350896 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082F00AtanShifted.lo = N3.frac (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c2383764a1a0a2d
  have hBridge24 : q11EdgeS004G016082F00AtanShifted.hi = N3.frac (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a94ba1fdf3021b03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (491810039458298470264802502192661499686927097379740770274158533311682115734548222161431018853342951541812555743743789107671727187037756489146384294788600684073114986630549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F00AtanShifted.hi) = N3.frac (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (491810039456661447742369994750648123854797841095893683100017812778079792174113220850279268129048353509150549001615262751526892418244469711505351243445124882824343416189547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F00AtanShifted.lo) = N3.frac (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082F00AtanPositive.lo = N3.frac (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fb3c0b6c8269a56
  have hBridge46 : q11EdgeS004G016082F00AtanPositive.hi = N3.frac (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00d5ecb758c2f7d8
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F00AtanShifted.hi) = q11EdgeS004G016082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F00AtanShifted.lo) = q11EdgeS004G016082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082F00AtanValue_exact : atanI q11EdgeS004G016082F00AtanArgument = q11EdgeS004G016082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082F00AtanArgument q11EdgeS004G016082F00AtanMagnitude q11EdgeS004G016082F00AtanPositive q11EdgeS004G016082F00AtanValue
    q11EdgeS004G016082F00AtanMagnitude_exact q11EdgeS004G016082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F00AtanArgument = N3.frac (4692164373491522) (1314972119140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt7 : (0 : Int) * 1314972119140625 ≤ (4692164373491522 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4692164373491522 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F00AtanPositive.lo = N3.frac (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fb3c0b6c8269a56
  have hBridge10 : q11EdgeS004G016082F00AtanPositive.hi = N3.frac (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00d5ecb758c2f7d8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1426679214238 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 812964302419853017507693564766518169835588547248732838229021704951155939933019708364640824917450229577607348608682775272205257059962793334848840231466151962030907857043456 rfl
  have hInt13 : (2335505997951430158882288394763563897887466556664683858374252395237221345469638991291767949371740953668963423992322262456076956340761571563478587870569668864692134004109931 : Int) * 1099511627776 < ((1426679214238 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 986960989727140519293382239598706486067715175456465568048747578201802395748725473821844786762485717185841024029573369730360554965298529053910724285909848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G016082F00AtanPositive.lo) = N3.frac (1426679214238) 1099511627776 := root129_rdn_cert (1426679214238 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1426679214240 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 812964318513793152590644619914101698445155777960024858976416654105477215128839592676213025264866898717628718545825802012242965189000601021282096679989542237953751030693887 rfl
  have hInt17 : (2335505997953067181413720528666312241403601191970357068827909634384349661061462839018684491774444277612557858792850468546039032972746139066132449982039451277884703397137813 : Int) * 1099511627776 ≤ (1426679214240 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 986960973633200384210431184451122957458147944745173547301352629047481120552905589510272586415069048045819654092430342990322846836260721367477467837386457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G016082F00AtanPositive.hi) = N3.frac (1426679214240) 1099511627776 := root129_rup_cert (1426679214240 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082F00AtanValue.lo = N3.frac (713339607119) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G016082F00AtanValue.hi = N3.frac (44583725445) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426679214238 : Int) * 549755813888 = (713339607119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082F00AtanPositive.lo) = q11EdgeS004G016082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1426679214240 : Int) * 34359738368 = (44583725445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082F00AtanPositive.hi) = q11EdgeS004G016082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082F00 : EV := ⟨⟨((518619068175 : Rat) / 549755813888), ((1037238136357 : Rat) / 1099511627776)⟩, ⟨((2193813380423 : Rat) / 2199023255552), ((1096906690213 : Rat) / 1099511627776)⟩, ⟨((713339607119 : Rat) / 549755813888), ((44583725445 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G016082F00AtU_exact : edge q11EdgeS004G016082F00U q11EdgeS004G016082Y = q11EdgeS004G016082F00 := by
  refine q11Edge082_exact q11EdgeS004G016082F00U q11EdgeS004G016082Y q11EdgeS004G016082F00LogArgument q11EdgeS004G016082F00AtanArgument q11EdgeS004G016082F00LogValue q11EdgeS004G016082F00AtanValue q11EdgeS004G016082F00
    q11EdgeS004G016082F00LogArgument_exact q11EdgeS004G016082F00AtanArgument_exact q11EdgeS004G016082F00LogValue_exact q11EdgeS004G016082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F00U = N3.frac (7038246560237283) (2695360683038125) := rfl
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
  have hInt18 : (0 : Int) * 2695360683038125 ≤ (7038246560237283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7038246560237283 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082F00LogValue.lo = N3.frac (2193813380423) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082F00LogValue.hi = N3.frac (1096906690213) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2193813380423 : Int) * (2199023255552 : Int) = (2193813380423 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.lo) = N3.frac (2193813380423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1096906690213 : Int) * (1099511627776 : Int) = (1096906690213 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.hi) = N3.frac (1096906690213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082F00AtanValue.lo = N3.frac (713339607119) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G016082F00AtanValue.hi = N3.frac (44583725445) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2193813380423 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-5209875129 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.lo) - (1 : Rat)) = N3.frac (-5209875129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7038246560237283 : Int) * (-5209875129 : Int) * (5927160824101360023633920000 : Int) = (-36668385705950021040234507 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.lo) - (1 : Rat))) = N3.frac (-36668385705950021040234507) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (713339607119 : Int) * (4741728659281088018907136 : Int) = (4502504135233019027578125 : Int) * 8625154185722 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.lo) = N3.frac (4502504135233019027578125) (4741728659281088018907136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-36668385705950021040234507 : Int) * 4741728659281088018907136 + (4502504135233019027578125 : Int) * 5927160824101360023633920000) * (5927160824101360023633920000 : Int) = (5591461783335323763432421743 : Int) * 5927160824101360023633920000 * 4741728659281088018907136 := rfl
  have hBridge57 : ((q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.lo)) = N3.frac (5591461783335323763432421743) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1096906690213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2604937563 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.hi) - (1 : Rat)) = N3.frac (-2604937563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7038246560237283 : Int) * (-2604937563 : Int) * (2963580412050680011816960000 : Int) = (-18334192842417640679761329 : Int) * 2695360683038125 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.hi) - (1 : Rat))) = N3.frac (-18334192842417640679761329) (2963580412050680011816960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (296358041205068001181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (44583725445 : Int) * (296358041205068001181696 : Int) = (281406508452458180859375 : Int) * 8625154185722 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.hi) = N3.frac (281406508452458180859375) (296358041205068001181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (296358041205068001181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18334192842417640679761329 : Int) * 296358041205068001181696 + (281406508452458180859375 : Int) * 2963580412050680011816960000) * (2963580412050680011816960000 : Int) = (2795730891682164167913988671 : Int) * 2963580412050680011816960000 * 296358041205068001181696 := rfl
  have hBridge77 : ((q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.hi)) = N3.frac (2795730891682164167913988671) (2963580412050680011816960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1037238136350 : Int) * 5927160824101360023633920000 ≤ (5591461783335323763432421743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4692827157117240174673133568 rfl
  have hInt80 : (5591461783335323763432421743 : Int) * 1099511627776 < ((1037238136350 : Int)+1) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234333666984119848960786431 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.lo))) = N3.frac (1037238136350) 1099511627776 := root129_rdn_cert (1037238136350 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2963580412050680011816960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1037238136357 : Int)-1) * 2963580412050680011816960000 < (2795730891682164167913988671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510363410046626218635165695 rfl
  have hInt84 : (2795730891682164167913988671 : Int) * 1099511627776 ≤ (1037238136357 : Int) * 2963580412050680011816960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2453217002004053793181794304 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.hi))) = N3.frac (1037238136357) 1099511627776 := root129_rup_cert (1037238136357 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082F00.g.lo = N3.frac (518619068175) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1037238136350 : Int) * 549755813888 = (518619068175 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.lo))) = q11EdgeS004G016082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082F00.g.hi = N3.frac (1037238136357) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1037238136357 : Int) * 1099511627776 = (1037238136357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F00AtanValue.hi))) = q11EdgeS004G016082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082F00.l.lo = N3.frac (2193813380423) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2193813380423 : Int) * 2199023255552 = (2193813380423 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.lo) = q11EdgeS004G016082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082F00.l.hi = N3.frac (1096906690213) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1096906690213 : Int) * 1099511627776 = (1096906690213 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F00LogValue.hi) = q11EdgeS004G016082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082F00.a.lo = N3.frac (713339607119) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (713339607119 : Int) * 549755813888 = (713339607119 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G016082F00AtanValue.lo = q11EdgeS004G016082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082F00.a.hi = N3.frac (44583725445) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (44583725445 : Int) * 34359738368 = (44583725445 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G016082F00AtanValue.hi = q11EdgeS004G016082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082F00_exact : edge (q11EdgeS004G016082X + frequencyEdge 0) q11EdgeS004G016082Y = q11EdgeS004G016082F00 := by
  rw [q11EdgeS004G016082F00U_exact]
  exact q11EdgeS004G016082F00AtU_exact

end Li2Lean.P0.Q11Data
end
