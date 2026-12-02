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
def q11EdgeS004G016082F02U : Rat := ((12428967926313533 : Rat) / 2695360683038125)
def q11EdgeS004G016082F02LogArgument : Rat := ((633479339920376773335730404283981 : Rat) / 29059876846670990964320814062500)
def q11EdgeS004G016082F02AtanArgument : Rat := ((24857935852627066 : Rat) / 3944916357421875)
theorem q11EdgeS004G016082F02U_exact : q11EdgeS004G016082X + frequencyEdge 2 = q11EdgeS004G016082F02U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 2 + (5 : Int) * 5390721366076250) * (2695360683038125 : Int) = (12428967926313533 : Int) * 5390721366076250 * 2 := rfl
  have hBridge7 : (q11EdgeS004G016082X + frequencyEdge 2) = N3.frac (12428967926313533) (2695360683038125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082F02U = N3.frac (12428967926313533) (2695360683038125) := rfl
  have hInt9 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12428967926313533 : Int) * 2695360683038125 = (12428967926313533 : Int) * 2695360683038125 := rfl
  have hBridge12 : (q11EdgeS004G016082X + frequencyEdge 2) = q11EdgeS004G016082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082F02LogArgument_exact : q11EdgeS004G016082F02U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082F02LogArgument := by
  have hBridge1 : q11EdgeS004G016082F02U = N3.frac (12428967926313533) (2695360683038125) := rfl
  have hInt2 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12428967926313533 : Int) * (12428967926313533 : Int) * (7264969211667747741080203515625 : Int) = (154479243713330524677583418942089 : Int) * 2695360683038125 * 2695360683038125 := rfl
  have hBridge6 : (q11EdgeS004G016082F02U * q11EdgeS004G016082F02U) = N3.frac (154479243713330524677583418942089) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02U ^ 2) = (q11EdgeS004G016082F02U * q11EdgeS004G016082F02U) := pow_two q11EdgeS004G016082F02U
  have hBridge8 : (q11EdgeS004G016082F02U ^ 2) = N3.frac (154479243713330524677583418942089) (7264969211667747741080203515625) := hBridge7.trans hBridge6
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
  have hInt20 : ((154479243713330524677583418942089 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 7264969211667747741080203515625) * (29059876846670990964320814062500 : Int) = (633479339920376773335730404283981 : Int) * 7264969211667747741080203515625 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082F02U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (633479339920376773335730404283981) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082F02LogArgument = N3.frac (633479339920376773335730404283981) (29059876846670990964320814062500) := rfl
  have hInt23 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633479339920376773335730404283981 : Int) * 29059876846670990964320814062500 = (633479339920376773335730404283981 : Int) * 29059876846670990964320814062500 := rfl
  have hBridge26 : ((q11EdgeS004G016082F02U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082F02AtanArgument_exact : q11EdgeS004G016082F02U / q11EdgeS004G016082Y = q11EdgeS004G016082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G016082F02U = N3.frac (12428967926313533) (2695360683038125) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12428967926313533 : Int) * 8625154185722 * (3944916357421875 : Int) = (24857935852627066 : Int) * 2695360683038125 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082F02U / q11EdgeS004G016082Y) = N3.frac (24857935852627066) (3944916357421875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082F02AtanArgument = N3.frac (24857935852627066) (3944916357421875) := rfl
  have hInt10 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24857935852627066 : Int) * 3944916357421875 = (24857935852627066 : Int) * 3944916357421875 := rfl
  have hBridge13 : (q11EdgeS004G016082F02U / q11EdgeS004G016082Y) = q11EdgeS004G016082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082F02LogK : Int := 5
def q11EdgeS004G016082F02LogDown : Rat := ((749011583773 : Rat) / 1099511627776)
def q11EdgeS004G016082F02LogUp : Rat := ((374505791887 : Rat) / 549755813888)
def q11EdgeS004G016082F02LogY : Rat := ((-350500044003 : Rat) / 1848523211549)
theorem q11EdgeS004G016082F02LogK_exact : logRed q11EdgeS004G016082F02LogArgument = q11EdgeS004G016082F02LogK := by
  have hBridge1 : q11EdgeS004G016082F02LogArgument = N3.frac (633479339920376773335730404283981) (29059876846670990964320814062500) := rfl
  have hInt2 : (29059876846670990964320814062500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7785574421261910729658683924421 : Int) * 633479339920376773335730404283981 + (-169718563203304120324712017530000 : Int) * 29059876846670990964320814062500 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082F02LogArgument.num = (633479339920376773335730404283981 : Int) ∧ q11EdgeS004G016082F02LogArgument.den = (29059876846670990964320814062500 : Nat) := N3.canonical hInt2 (7785574421261910729658683924421) (-169718563203304120324712017530000) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 633479339920376773335730404283981 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (633479339920376773335730404283981 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 633479339920376773335730404283981 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 29059876846670990964320814062500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (29059876846670990964320814062500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 29059876846670990964320814062500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (633479339920376773335730404283981 : Int) * 1 * (464958029546735855429133025000000 : Int) = (633479339920376773335730404283981 : Int) * 29059876846670990964320814062500 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082F02LogArgument / pow2z (4 : Int)) = N3.frac (633479339920376773335730404283981) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt41 : (4 : Int) * 464958029546735855429133025000000 < (633479339920376773335730404283981 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40605901574186898290659112851942 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G016082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (108 : Int) - 104 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G016082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 633479339920376773335730404283981 : Int) - (Nat.log2 29059876846670990964320814062500 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G016082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G016082F02LogDown_exact : rdn (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK) = q11EdgeS004G016082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogArgument = N3.frac (633479339920376773335730404283981) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (633479339920376773335730404283981 : Int) * 1 * (929916059093471710858266050000000 : Int) = (633479339920376773335730404283981 : Int) * 29059876846670990964320814062500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK) = N3.frac (633479339920376773335730404283981) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749011583773 : Int) * 929916059093471710858266050000000 ≤ (633479339920376773335730404283981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771579486669754917077706421456256 rfl
  have hInt18 : (633479339920376773335730404283981 : Int) * 1099511627776 < ((749011583773 : Int)+1) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158336572423716793780559628543743 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK)) = N3.frac (749011583773) 1099511627776 := root129_rdn_cert (749011583773 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F02LogDown = N3.frac (749011583773) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749011583773 : Int) * 1099511627776 = (749011583773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK)) = q11EdgeS004G016082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F02LogUp_exact : rup (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK) = q11EdgeS004G016082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogArgument = N3.frac (633479339920376773335730404283981) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (633479339920376773335730404283981 : Int) * 1 * (929916059093471710858266050000000 : Int) = (633479339920376773335730404283981 : Int) * 29059876846670990964320814062500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK) = N3.frac (633479339920376773335730404283981) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749011583774 : Int)-1) * 929916059093471710858266050000000 < (633479339920376773335730404283981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771579486669754917077706421456255 rfl
  have hInt18 : (633479339920376773335730404283981 : Int) * 1099511627776 ≤ (749011583774 : Int) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158336572423716793780559628543744 rfl
  have hBridge19 : (rup (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK)) = N3.frac (749011583774) 1099511627776 := root129_rup_cert (749011583774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F02LogUp = N3.frac (374505791887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749011583774 : Int) * 549755813888 = (374505791887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082F02LogArgument / pow2z q11EdgeS004G016082F02LogK)) = q11EdgeS004G016082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F02LogY_exact : logCoordinate q11EdgeS004G016082F02LogDown = q11EdgeS004G016082F02LogY := by
  have hBridge1 : q11EdgeS004G016082F02LogDown = N3.frac (749011583773) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((749011583773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-350500044003 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082F02LogDown - (1 : Rat)) = N3.frac (-350500044003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((749011583773 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1848523211549 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082F02LogDown + (1 : Rat)) = N3.frac (1848523211549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-350500044003 : Int) * 1099511627776 * (1848523211549 : Int) = (-350500044003 : Int) * 1099511627776 * (1848523211549 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082F02LogDown - (1 : Rat)) / (q11EdgeS004G016082F02LogDown + (1 : Rat))) = N3.frac (-350500044003) (1848523211549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082F02LogDown = ((q11EdgeS004G016082F02LogDown - (1 : Rat)) / (q11EdgeS004G016082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082F02LogDown = N3.frac (-350500044003) (1848523211549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt23 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-350500044003 : Int) * 1848523211549 = (-350500044003 : Int) * 1848523211549 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082F02LogDown = q11EdgeS004G016082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082F02LogH0 : Rat := ((25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236 : Rat) / 25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055)
def q11EdgeS004G016082F02LogH1 : Rat := ((7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727 : Rat) / 22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165)
def q11EdgeS004G016082F02LogH2 : Rat := ((450471158824151504981574644269037176539159487317311228156048800366495711136 : Rat) / 2194381530450930378433118326864609560238846660920338884155112796270291001055)
def q11EdgeS004G016082F02LogH3 : Rat := ((18876395974202696537144458684845808653484164082465 : Rat) / 128437640411666983933465399478704890092470421506811)
def q11EdgeS004G016082F02LogH4 : Rat := ((38693071227604663503149492 : Rat) / 338286768299907471690960699)
def q11EdgeS004G016082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F02LogP1 : Rat := ((122850280846104936264009 : Rat) / 3417038063635429006979401)
def q11EdgeS004G016082F02LogP2 : Rat := ((15092191503966857374724882315362732166548752081 : Rat) / 11676149128333362175769581770791353644770038318801)
def q11EdgeS004G016082F02LogP3 : Rat := ((1854079964845527269753112707342870565916778598560905456932741304152729 : Rat) / 39897846008198734153329424124811082913433575653097070621002050841278018201)
def q11EdgeS004G016082F02LogP4 : Rat := ((227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561 : Rat) / 136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601)
def q11EdgeS004G016082F02LogP5 : Rat := ((27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049 : Rat) / 465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001)
def q11EdgeS004G016082F02LogP6 : Rat := ((3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441 : Rat) / 1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401)
theorem q11EdgeS004G016082F02LogH6_exact : hsum (q11EdgeS004G016082F02LogY ^ 2) 6 0 = q11EdgeS004G016082F02LogH6 := by
  have hBridge1 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt2 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge6 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge8 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082F02LogH5_exact : hsum (q11EdgeS004G016082F02LogY ^ 2) 5 1 = q11EdgeS004G016082F02LogH5 := by
  have hBridge1 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt2 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge6 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge8 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122850280846104936264009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3417038063635429006979401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH6)) = q11EdgeS004G016082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 5 0 q11EdgeS004G016082F02LogH6 q11EdgeS004G016082F02LogH5 q11EdgeS004G016082F02LogH6_exact hBridge32
theorem q11EdgeS004G016082F02LogH4_exact : hsum (q11EdgeS004G016082F02LogY ^ 2) 4 2 = q11EdgeS004G016082F02LogH4 := by
  have hBridge1 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt2 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge6 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge8 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogH4 = N3.frac (38693071227604663503149492) (338286768299907471690960699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37587418699989719076773411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122850280846104936264009 : Int) * (1 : Int) * (37587418699989719076773411 : Int) = (122850280846104936264009 : Int) * 3417038063635429006979401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH5) = N3.frac (122850280846104936264009) (37587418699989719076773411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37587418699989719076773411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338286768299907471690960699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37587418699989719076773411 + (122850280846104936264009 : Int) * 9) * (338286768299907471690960699 : Int) = (38693071227604663503149492 : Int) * 9 * 37587418699989719076773411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH5)) = N3.frac (38693071227604663503149492) (338286768299907471690960699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338286768299907471690960699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338286768299907471690960699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38693071227604663503149492 : Int) * 338286768299907471690960699 = (38693071227604663503149492 : Int) * 338286768299907471690960699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH5)) = q11EdgeS004G016082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 4 1 q11EdgeS004G016082F02LogH5 q11EdgeS004G016082F02LogH4 q11EdgeS004G016082F02LogH5_exact hBridge32
theorem q11EdgeS004G016082F02LogH3_exact : hsum (q11EdgeS004G016082F02LogY ^ 2) 3 3 = q11EdgeS004G016082F02LogH3 := by
  have hBridge1 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt2 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge6 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge8 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogH3 = N3.frac (18876395974202696537144458684845808653484164082465) (128437640411666983933465399478704890092470421506811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F02LogH4 = N3.frac (38693071227604663503149492) (338286768299907471690960699) := rfl
  have hInt19 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338286768299907471690960699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128437640411666983933465399478704890092470421506811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122850280846104936264009 : Int) * (38693071227604663503149492 : Int) * (128437640411666983933465399478704890092470421506811 : Int) = (528161629678841689506544473602252925988389581492 : Int) * 3417038063635429006979401 * 338286768299907471690960699 := rfl
  have hBridge23 : ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH4) = N3.frac (528161629678841689506544473602252925988389581492) (128437640411666983933465399478704890092470421506811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128437640411666983933465399478704890092470421506811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128437640411666983933465399478704890092470421506811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128437640411666983933465399478704890092470421506811 + (528161629678841689506544473602252925988389581492 : Int) * 7) * (128437640411666983933465399478704890092470421506811 : Int) = (18876395974202696537144458684845808653484164082465 : Int) * 7 * 128437640411666983933465399478704890092470421506811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH4)) = N3.frac (18876395974202696537144458684845808653484164082465) (128437640411666983933465399478704890092470421506811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128437640411666983933465399478704890092470421506811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128437640411666983933465399478704890092470421506811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18876395974202696537144458684845808653484164082465 : Int) * 128437640411666983933465399478704890092470421506811 = (18876395974202696537144458684845808653484164082465 : Int) * 128437640411666983933465399478704890092470421506811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH4)) = q11EdgeS004G016082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 3 2 q11EdgeS004G016082F02LogH4 q11EdgeS004G016082F02LogH3 q11EdgeS004G016082F02LogH4_exact hBridge32
theorem q11EdgeS004G016082F02LogH2_exact : hsum (q11EdgeS004G016082F02LogY ^ 2) 2 4 = q11EdgeS004G016082F02LogH2 := by
  have hBridge1 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt2 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge6 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge8 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogH2 = N3.frac (450471158824151504981574644269037176539159487317311228156048800366495711136) (2194381530450930378433118326864609560238846660920338884155112796270291001055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F02LogH3 = N3.frac (18876395974202696537144458684845808653484164082465) (128437640411666983933465399478704890092470421506811) := rfl
  have hInt19 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128437640411666983933465399478704890092470421506811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438876306090186075686623665372921912047769332184067776831022559254058200211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122850280846104936264009 : Int) * (18876395974202696537144458684845808653484164082465 : Int) * (438876306090186075686623665372921912047769332184067776831022559254058200211 : Int) = (2318970546793085858990195779223052898278031026648690265005248222487502185 : Int) * 3417038063635429006979401 * 128437640411666983933465399478704890092470421506811 := rfl
  have hBridge23 : ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH3) = N3.frac (2318970546793085858990195779223052898278031026648690265005248222487502185) (438876306090186075686623665372921912047769332184067776831022559254058200211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438876306090186075686623665372921912047769332184067776831022559254058200211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2194381530450930378433118326864609560238846660920338884155112796270291001055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438876306090186075686623665372921912047769332184067776831022559254058200211 + (2318970546793085858990195779223052898278031026648690265005248222487502185 : Int) * 5) * (2194381530450930378433118326864609560238846660920338884155112796270291001055 : Int) = (450471158824151504981574644269037176539159487317311228156048800366495711136 : Int) * 5 * 438876306090186075686623665372921912047769332184067776831022559254058200211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH3)) = N3.frac (450471158824151504981574644269037176539159487317311228156048800366495711136) (2194381530450930378433118326864609560238846660920338884155112796270291001055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2194381530450930378433118326864609560238846660920338884155112796270291001055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2194381530450930378433118326864609560238846660920338884155112796270291001055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (450471158824151504981574644269037176539159487317311228156048800366495711136 : Int) * 2194381530450930378433118326864609560238846660920338884155112796270291001055 = (450471158824151504981574644269037176539159487317311228156048800366495711136 : Int) * 2194381530450930378433118326864609560238846660920338884155112796270291001055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH3)) = q11EdgeS004G016082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 2 3 q11EdgeS004G016082F02LogH3 q11EdgeS004G016082F02LogH2 q11EdgeS004G016082F02LogH3_exact hBridge32
theorem q11EdgeS004G016082F02LogH1_exact : hsum (q11EdgeS004G016082F02LogY ^ 2) 1 5 = q11EdgeS004G016082F02LogH1 := by
  have hBridge1 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt2 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge6 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge8 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogH1 = N3.frac (7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727) (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F02LogH2 = N3.frac (450471158824151504981574644269037176539159487317311228156048800366495711136) (2194381530450930378433118326864609560238846660920338884155112796270291001055) := rfl
  have hInt19 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2194381530450930378433118326864609560238846660920338884155112796270291001055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7498285215689396333697332510127378194457566883475445502259484661807822084123621302376042878054268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122850280846104936264009 : Int) * (450471158824151504981574644269037176539159487317311228156048800366495711136 : Int) * (7498285215689396333697332510127378194457566883475445502259484661807822084123621302376042878054268055 : Int) = (55340508374617354275090824436095922715402181277698608677447864296899189013077636030957933497304224 : Int) * 3417038063635429006979401 * 2194381530450930378433118326864609560238846660920338884155112796270291001055 := rfl
  have hBridge23 : ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH2) = N3.frac (55340508374617354275090824436095922715402181277698608677447864296899189013077636030957933497304224) (7498285215689396333697332510127378194457566883475445502259484661807822084123621302376042878054268055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7498285215689396333697332510127378194457566883475445502259484661807822084123621302376042878054268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7498285215689396333697332510127378194457566883475445502259484661807822084123621302376042878054268055 + (55340508374617354275090824436095922715402181277698608677447864296899189013077636030957933497304224 : Int) * 3) * (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 : Int) = (7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727 : Int) * 3 * 7498285215689396333697332510127378194457566883475445502259484661807822084123621302376042878054268055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH2)) = N3.frac (7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727) (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727 : Int) * 22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 = (7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727 : Int) * 22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH2)) = q11EdgeS004G016082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 1 4 q11EdgeS004G016082F02LogH2 q11EdgeS004G016082F02LogH1 q11EdgeS004G016082F02LogH2_exact hBridge32
theorem q11EdgeS004G016082F02LogH0_exact : hsum (q11EdgeS004G016082F02LogY ^ 2) 0 6 = q11EdgeS004G016082F02LogH0 := by
  have hBridge1 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt2 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge6 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge8 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F02LogH0 = N3.frac (25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236) (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F02LogH1 = N3.frac (7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727) (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165) := rfl
  have hInt19 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122850280846104936264009 : Int) * (7664306740813248396522604983435665962603773427308541328291828254698519651162854210468916678546180727 : Int) * (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) = (313854078533200919888653709790564377824331574359841597588225551466545825678846306597291969055351849594963533483022366518181 : Int) * 3417038063635429006979401 * 22494855647068189001091997530382134583372700650426336506778453985423466252370863907128128634162804165 := rfl
  have hBridge23 : ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH1) = N3.frac (313854078533200919888653709790564377824331574359841597588225551466545825678846306597291969055351849594963533483022366518181) (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 + (313854078533200919888653709790564377824331574359841597588225551466545825678846306597291969055351849594963533483022366518181 : Int) * 1) * (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) = (25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236 : Int) * 1 * 25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH1)) = N3.frac (25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236) (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236 : Int) * 25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 = (25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236 : Int) * 25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F02LogY ^ 2) * q11EdgeS004G016082F02LogH1)) = q11EdgeS004G016082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 0 5 q11EdgeS004G016082F02LogH1 q11EdgeS004G016082F02LogH0 q11EdgeS004G016082F02LogH1_exact hBridge32
theorem q11EdgeS004G016082F02LogP0_exact : (q11EdgeS004G016082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F02LogP0 := by
  have hBridge1 : q11EdgeS004G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082F02LogP1_exact : (q11EdgeS004G016082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F02LogP1 := by
  have hBridge1 : q11EdgeS004G016082F02LogP1 = N3.frac (122850280846104936264009) (3417038063635429006979401) := rfl
  have hBridge2 : q11EdgeS004G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt4 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge8 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge10 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122850280846104936264009 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1 * 3417038063635429006979401 := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogP0 * (q11EdgeS004G016082F02LogY ^ 2)) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122850280846104936264009 : Int) * 3417038063635429006979401 = (122850280846104936264009 : Int) * 3417038063635429006979401 := rfl
  have hBridge19 : (q11EdgeS004G016082F02LogP0 * (q11EdgeS004G016082F02LogY ^ 2)) = q11EdgeS004G016082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 0 q11EdgeS004G016082F02LogP0 q11EdgeS004G016082F02LogP1 q11EdgeS004G016082F02LogP0_exact hBridge19
theorem q11EdgeS004G016082F02LogP2_exact : (q11EdgeS004G016082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F02LogP2 := by
  have hBridge1 : q11EdgeS004G016082F02LogP2 = N3.frac (15092191503966857374724882315362732166548752081) (11676149128333362175769581770791353644770038318801) := rfl
  have hBridge2 : q11EdgeS004G016082F02LogP1 = N3.frac (122850280846104936264009) (3417038063635429006979401) := rfl
  have hBridge3 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt4 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge8 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge10 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge9.trans hBridge8
  have hInt11 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11676149128333362175769581770791353644770038318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122850280846104936264009 : Int) * (122850280846104936264009 : Int) * (11676149128333362175769581770791353644770038318801 : Int) = (15092191503966857374724882315362732166548752081 : Int) * 3417038063635429006979401 * 3417038063635429006979401 := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogP1 * (q11EdgeS004G016082F02LogY ^ 2)) = N3.frac (15092191503966857374724882315362732166548752081) (11676149128333362175769581770791353644770038318801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11676149128333362175769581770791353644770038318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11676149128333362175769581770791353644770038318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15092191503966857374724882315362732166548752081 : Int) * 11676149128333362175769581770791353644770038318801 = (15092191503966857374724882315362732166548752081 : Int) * 11676149128333362175769581770791353644770038318801 := rfl
  have hBridge19 : (q11EdgeS004G016082F02LogP1 * (q11EdgeS004G016082F02LogY ^ 2)) = q11EdgeS004G016082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 1 q11EdgeS004G016082F02LogP1 q11EdgeS004G016082F02LogP2 q11EdgeS004G016082F02LogP1_exact hBridge19
theorem q11EdgeS004G016082F02LogP3_exact : (q11EdgeS004G016082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F02LogP3 := by
  have hBridge1 : q11EdgeS004G016082F02LogP3 = N3.frac (1854079964845527269753112707342870565916778598560905456932741304152729) (39897846008198734153329424124811082913433575653097070621002050841278018201) := rfl
  have hBridge2 : q11EdgeS004G016082F02LogP2 = N3.frac (15092191503966857374724882315362732166548752081) (11676149128333362175769581770791353644770038318801) := rfl
  have hBridge3 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt4 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge8 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge10 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge9.trans hBridge8
  have hInt11 : (11676149128333362175769581770791353644770038318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39897846008198734153329424124811082913433575653097070621002050841278018201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15092191503966857374724882315362732166548752081 : Int) * (122850280846104936264009 : Int) * (39897846008198734153329424124811082913433575653097070621002050841278018201 : Int) = (1854079964845527269753112707342870565916778598560905456932741304152729 : Int) * 11676149128333362175769581770791353644770038318801 * 3417038063635429006979401 := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogP2 * (q11EdgeS004G016082F02LogY ^ 2)) = N3.frac (1854079964845527269753112707342870565916778598560905456932741304152729) (39897846008198734153329424124811082913433575653097070621002050841278018201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39897846008198734153329424124811082913433575653097070621002050841278018201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39897846008198734153329424124811082913433575653097070621002050841278018201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1854079964845527269753112707342870565916778598560905456932741304152729 : Int) * 39897846008198734153329424124811082913433575653097070621002050841278018201 = (1854079964845527269753112707342870565916778598560905456932741304152729 : Int) * 39897846008198734153329424124811082913433575653097070621002050841278018201 := rfl
  have hBridge19 : (q11EdgeS004G016082F02LogP2 * (q11EdgeS004G016082F02LogY ^ 2)) = q11EdgeS004G016082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 2 q11EdgeS004G016082F02LogP2 q11EdgeS004G016082F02LogP3 q11EdgeS004G016082F02LogP2_exact hBridge19
theorem q11EdgeS004G016082F02LogP4_exact : (q11EdgeS004G016082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F02LogP4 := by
  have hBridge1 : q11EdgeS004G016082F02LogP4 = N3.frac (227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561) (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601) := rfl
  have hBridge2 : q11EdgeS004G016082F02LogP3 = N3.frac (1854079964845527269753112707342870565916778598560905456932741304152729) (39897846008198734153329424124811082913433575653097070621002050841278018201) := rfl
  have hBridge3 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt4 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge8 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge10 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge9.trans hBridge8
  have hInt11 : (39897846008198734153329424124811082913433575653097070621002050841278018201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1854079964845527269753112707342870565916778598560905456932741304152729 : Int) * (122850280846104936264009 : Int) * (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 : Int) = (227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561 : Int) * 39897846008198734153329424124811082913433575653097070621002050841278018201 * 3417038063635429006979401 := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogP3 * (q11EdgeS004G016082F02LogY ^ 2)) = N3.frac (227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561) (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561 : Int) * 136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 = (227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561 : Int) * 136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 := rfl
  have hBridge19 : (q11EdgeS004G016082F02LogP3 * (q11EdgeS004G016082F02LogY ^ 2)) = q11EdgeS004G016082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 3 q11EdgeS004G016082F02LogP3 q11EdgeS004G016082F02LogP4 q11EdgeS004G016082F02LogP3_exact hBridge19
theorem q11EdgeS004G016082F02LogP5_exact : (q11EdgeS004G016082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F02LogP5 := by
  have hBridge1 : q11EdgeS004G016082F02LogP5 = N3.frac (27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049) (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001) := rfl
  have hBridge2 : q11EdgeS004G016082F02LogP4 = N3.frac (227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561) (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601) := rfl
  have hBridge3 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt4 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge8 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge10 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge9.trans hBridge8
  have hInt11 : (136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227774244392409392320806324868244677034010470515398485136382615150321846648177403738401830561 : Int) * (122850280846104936264009 : Int) * (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 : Int) = (27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049 : Int) * 136332458467079933339951500184134148990137579699553554586536084760142219711338569134109870510077601 * 3417038063635429006979401 := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogP4 * (q11EdgeS004G016082F02LogY ^ 2)) = N3.frac (27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049) (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049 : Int) * 465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 = (27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049 : Int) * 465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 := rfl
  have hBridge19 : (q11EdgeS004G016082F02LogP4 * (q11EdgeS004G016082F02LogY ^ 2)) = q11EdgeS004G016082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 4 q11EdgeS004G016082F02LogP4 q11EdgeS004G016082F02LogP5 q11EdgeS004G016082F02LogP4_exact hBridge19
theorem q11EdgeS004G016082F02LogP6_exact : (q11EdgeS004G016082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F02LogP6 := by
  have hBridge1 : q11EdgeS004G016082F02LogP6 = N3.frac (3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441) (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401) := rfl
  have hBridge2 : q11EdgeS004G016082F02LogP5 = N3.frac (27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049) (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001) := rfl
  have hBridge3 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hInt4 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge8 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge10 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge9.trans hBridge8
  have hInt11 : (465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27982129893116836255463265099025159910402883742090956128413635049465083476492589819814988755396716852669477980579049 : Int) * (122850280846104936264009 : Int) * (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 : Int) = (3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441 : Int) * 465853199891008363388914026623006091440708139935370795855964858478412006284829710451187903198790809362250527273735118497001 * 3417038063635429006979401 := rfl
  have hBridge15 : (q11EdgeS004G016082F02LogP5 * (q11EdgeS004G016082F02LogY ^ 2)) = N3.frac (3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441) (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441 : Int) * 1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 = (3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441 : Int) * 1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 := rfl
  have hBridge19 : (q11EdgeS004G016082F02LogP5 * (q11EdgeS004G016082F02LogY ^ 2)) = q11EdgeS004G016082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02LogY ^ 2) 5 q11EdgeS004G016082F02LogP5 q11EdgeS004G016082F02LogP6 q11EdgeS004G016082F02LogP5_exact hBridge19
def q11EdgeS004G016082F02LogPositive : QI := ⟨((3388550762973 : Rat) / 1099511627776), ((847137691211 : Rat) / 274877906944)⟩
theorem q11EdgeS004G016082F02LogPositive_exact : logPos q11EdgeS004G016082F02LogArgument q11EdgeS004G016082F02LogK = q11EdgeS004G016082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082F02LogArgument q11EdgeS004G016082F02LogK q11EdgeS004G016082F02LogDown q11EdgeS004G016082F02LogUp q11EdgeS004G016082F02LogY q11EdgeS004G016082F02LogH0 q11EdgeS004G016082F02LogP6 q11EdgeS004G016082F02LogPositive
    q11EdgeS004G016082F02LogDown_exact q11EdgeS004G016082F02LogUp_exact q11EdgeS004G016082F02LogY_exact q11EdgeS004G016082F02LogH0_exact q11EdgeS004G016082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F02LogDown = N3.frac (749011583773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082F02LogUp = N3.frac (374505791887) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082F02LogY = N3.frac (-350500044003) (1848523211549) := rfl
  have hBridge7 : q11EdgeS004G016082F02LogH0 = N3.frac (25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236) (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055) := rfl
  have hBridge8 : q11EdgeS004G016082F02LogP6 = N3.frac (3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441) (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (749011583773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749011583772 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1848523211549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848523211548 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-350500044003 : Int) * 1 < (0 : Int) * 1848523211549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350500044002 rfl
  have hBridge16 : q11EdgeS004G016082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082F02LogY) = N3.frac (350500044003) (1848523211549) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-350500044003) (1848523211549))
  have hInt18 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-350500044003 : Int) * (25935780072538660906278925174055899407063279270805235369666292767779206171344480381412626644988846364518742533538453883853236 : Int) * (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 : Int) = (-9090492056676931179569459132498137176157420993422712750310807586532492423644649531356295862368400910208025835923455789583145469193943708 : Int) * 1848523211549 * 25621925994005459986390271464265335029238947696445393772078067216312660345665634074815334675933494514923779000055431517335055 := rfl
  have hBridge22 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0) = N3.frac (-9090492056676931179569459132498137176157420993422712750310807586532492423644649531356295862368400910208025835923455789583145469193943708) (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9090492056676931179569459132498137176157420993422712750310807586532492423644649531356295862368400910208025835923455789583145469193943708 : Int) * (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 : Int) = (-18180984113353862359138918264996274352314841986845425500621615173064984847289299062712591724736801820416051671846911579166290938387887416 : Int) * 1 * 47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) = N3.frac (-18180984113353862359138918264996274352314841986845425500621615173064984847289299062712591724736801820416051671846911579166290938387887416) (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2942549706628079253580034472214805116620424280680554486523515982954323756420820238586382996848212284340497468778578323131149801039742295292621785577966958355149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350500044003 : Int) * (3437612516041591636444655358532577011968086924433052871446194896720517056871854742176068354311482914896358250929532647251381709260558147441 : Int) * (2942549706628079253580034472214805116620424280680554486523515982954323756420820238586382996848212284340497468778578323131149801039742295292621785577966958355149 : Int) = (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323 : Int) * 1848523211549 * 1591838116093939665356174743717765079401738305837805439716797149024168851297454192055628261954062295259822555011961784032790693265328008202087276401 := rfl
  have hBridge32 : ((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) = N3.frac (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323) (2942549706628079253580034472214805116620424280680554486523515982954323756420820238586382996848212284340497468778578323131149801039742295292621785577966958355149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1848523211549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-350500044003 : Int) * (-350500044003 : Int) * (3417038063635429006979401 : Int) = (122850280846104936264009 : Int) * 1848523211549 * 1848523211549 := rfl
  have hBridge37 : (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) = N3.frac (122850280846104936264009) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082F02LogY ^ 2) = (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogY) := pow_two q11EdgeS004G016082F02LogY
  have hBridge39 : (q11EdgeS004G016082F02LogY ^ 2) = N3.frac (122850280846104936264009) (3417038063635429006979401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3417038063635429006979401 - (122850280846104936264009 : Int) * 1) * (3417038063635429006979401 : Int) = (3294187782789324070715392 : Int) * 1 * 3417038063635429006979401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2)) = N3.frac (3294187782789324070715392) (3417038063635429006979401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2942549706628079253580034472214805116620424280680554486523515982954323756420820238586382996848212284340497468778578323131149801039742295292621785577966958355149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3417038063635429006979401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2836758360107845793166760182545276773435714826991730510389528659220779619898899320857846606769661052793189230734972829761561082670763879591100690743694047838208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3294187782789324070715392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323 : Int) * 3417038063635429006979401 * (2836758360107845793166760182545276773435714826991730510389528659220779619898899320857846606769661052793189230734972829761561082670763879591100690743694047838208 : Int) = (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323 : Int) * 2942549706628079253580034472214805116620424280680554486523515982954323756420820238586382996848212284340497468778578323131149801039742295292621785577966958355149 * (3294187782789324070715392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))) = N3.frac (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323) (2836758360107845793166760182545276773435714826991730510389528659220779619898899320857846606769661052793189230734972829761561082670763879591100690743694047838208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2836758360107845793166760182545276773435714826991730510389528659220779619898899320857846606769661052793189230734972829761561082670763879591100690743694047838208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323 : Int) * (1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 : Int) = (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323 : Int) * 1 * 2836758360107845793166760182545276773435714826991730510389528659220779619898899320857846606769661052793189230734972829761561082670763879591100690743694047838208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2)))) = N3.frac (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323) (1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G016082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G016082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((374505791887 : Int) * 1099511627776 - (749011583773 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G016082F02LogUp - q11EdgeS004G016082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749011583773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (749011583773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (749011583773 : Int) = (1 : Int) * 1099511627776 * (749011583773 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082F02LogUp - q11EdgeS004G016082F02LogDown) / q11EdgeS004G016082F02LogDown) = N3.frac (1) (749011583773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18180984113353862359138918264996274352314841986845425500621615173064984847289299062712591724736801820416051671846911579166290938387887416 : Int) * 1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 - (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323 : Int) * 47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195) * (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) = (-29945787938917126005556009239162038594225500487391432408830215831774550762146865549343290276912366847813867646612538225132686997120021756067688606319631738701301 : Int) * 47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 * 1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) = N3.frac (-29945787938917126005556009239162038594225500487391432408830215831774550762146865549343290276912366847813867646612538225132686997120021756067688606319631738701301) (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29945787938917126005556009239162038594225500487391432408830215831774550762146865549343290276912366847813867646612538225132686997120021756067688606319631738701301 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720) * (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 : Int) = (4585632948043658903994153665875181047962981582022729481315069423949844308002576526917745836492019578115510570350630189091941067675216884947446882128991531911613157279408541599 : Int) * 78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) + ((q11EdgeS004G016082F02LogK : Rat) * L2.lo)) = N3.frac (4585632948043658903994153665875181047962981582022729481315069423949844308002576526917745836492019578115510570350630189091941067675216884947446882128991531911613157279408541599) (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18180984113353862359138918264996274352314841986845425500621615173064984847289299062712591724736801820416051671846911579166290938387887416 : Int) * 1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 + (1204883338137841411952008481639837984203800724645513967269516813547455268826497140664936178159710556439356271135253308513834366098374983270410661846323 : Int) * 47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195) * (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) = (-29945787806379958810393453924441105613843322224973352697823679432127701271926785978428604803769387250245706438283348400254823060598241485246440446574458935605771 : Int) * 47362724924509777016283158438813687898121227413146474867069672134242969383877858362099089794269846440265279866129990117445229934478550195 * 1418379180053922896583380091272638386717857413495865255194764329610389809949449660428923303384830526396594615367486414880780541335381939795550345371847023919104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) = N3.frac (-29945787806379958810393453924441105613843322224973352697823679432127701271926785978428604803769387250245706438283348400254823060598241485246440446574458935605771) (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749011583773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29945787806379958810393453924441105613843322224973352697823679432127701271926785978428604803769387250245706438283348400254823060598241485246440446574458935605771 : Int) * 749011583773 + (1 : Int) * 78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720) * (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) = (-29945787806275807076838144581149105037858533127214846892213263923641685175071737747915102252051634563357895182649489126225093490990955488886870221473136991173131 : Int) * 78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 * 749011583773 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) + ((q11EdgeS004G016082F02LogUp - q11EdgeS004G016082F02LogDown) / q11EdgeS004G016082F02LogDown)) = N3.frac (-29945787806275807076838144581149105037858533127214846892213263923641685175071737747915102252051634563357895182649489126225093490990955488886870221473136991173131) (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29945787806275807076838144581149105037858533127214846892213263923641685175071737747915102252051634563357895182649489126225093490990955488886870221473136991173131 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720) * (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 : Int) = (4585632950573591287132961323737420167548541367584797678049771776413456454995330280428622400948898830379036082519397688894848191724501343704333040761531753716650586039503335521 : Int) * 78010854902965759312085905019995111269482157742272589035712038128571439547219731323590781686165678951812703845211752818442929773446006688755268995451586315550720 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) + ((q11EdgeS004G016082F02LogUp - q11EdgeS004G016082F02LogDown) / q11EdgeS004G016082F02LogDown)) + ((q11EdgeS004G016082F02LogK : Rat) * L2.hi)) = N3.frac (4585632950573591287132961323737420167548541367584797678049771776413456454995330280428622400948898830379036082519397688894848191724501343704333040761531753716650586039503335521) (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3388550762973 : Int) * 1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 ≤ (4585632948043658903994153665875181047962981582022729481315069423949844308002576526917745836492019578115510570350630189091941067675216884947446882128991531911613157279408541599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 776421425753891010075360914963674273518138255097450474676258408381876490219088490495892132875796591770377307291816115256287953078818506755081930691552747101189220034699853824 rfl
  have hInt115 : (4585632948043658903994153665875181047962981582022729481315069423949844308002576526917745836492019578115510570350630189091941067675216884947446882128991531911613157279408541599 : Int) * 1099511627776 < ((3388550762973 : Int)+1) * 1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711517548683169523678718999510719786034667793148410369663341928237909572922156995259852451897566120170630380185519868371850203305573405490768994667249787298810779965300146175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) + ((q11EdgeS004G016082F02LogK : Rat) * L2.lo))) = N3.frac (3388550762973) 1099511627776 := root129_rdn_cert (3388550762973 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3388550764844 : Int)-1) * 1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 < (4585632950573591287132961323737420167548541367584797678049771776413456454995330280428622400948898830379036082519397688894848191724501343704333040761531753716650586039503335521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20611976615996941830539587510745237285934108231263143746304478110801215567796433847410624038193659271651460653697871013447210108980334201905028379605631718653477276191031295 rfl
  have hInt119 : (4585632950573591287132961323737420167548541367584797678049771776413456454995330280428622400948898830379036082519397688894848191724501343704333040761531753716650586039503335521 : Int) * 1099511627776 ≤ (3388550764844 : Int) * 1487938974437060533754079914474394059552806048245860844339600336619786063141245485755744584773362711941007687477335983628138156384391912245850925358802534400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1467326997821063591923540326963648822266871940014597700593295858508984847573449051908333960735169052669356226823638112614690946275411578043945896979196902681346522723808968704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) + ((q11EdgeS004G016082F02LogUp - q11EdgeS004G016082F02LogDown) / q11EdgeS004G016082F02LogDown)) + ((q11EdgeS004G016082F02LogK : Rat) * L2.hi))) = N3.frac (3388550764844) 1099511627776 := root129_rup_cert (3388550764844 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082F02LogPositive.lo = N3.frac (3388550762973) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G016082F02LogPositive.hi = N3.frac (847137691211) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3388550762973 : Int) * 1099511627776 = (3388550762973 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) + ((q11EdgeS004G016082F02LogK : Rat) * L2.lo))) = q11EdgeS004G016082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3388550764844 : Int) * 274877906944 = (847137691211 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082F02LogY * q11EdgeS004G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F02LogY) * q11EdgeS004G016082F02LogP6) / ((1 : Rat) - (q11EdgeS004G016082F02LogY ^ 2))))) + ((q11EdgeS004G016082F02LogUp - q11EdgeS004G016082F02LogDown) / q11EdgeS004G016082F02LogDown)) + ((q11EdgeS004G016082F02LogK : Rat) * L2.hi))) = q11EdgeS004G016082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082F02LogValue : QI := ⟨((3388550762973 : Rat) / 1099511627776), ((847137691211 : Rat) / 274877906944)⟩
theorem q11EdgeS004G016082F02LogValue_exact : logI q11EdgeS004G016082F02LogArgument = q11EdgeS004G016082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082F02LogArgument q11EdgeS004G016082F02LogK q11EdgeS004G016082F02LogPositive q11EdgeS004G016082F02LogValue q11EdgeS004G016082F02LogK_exact q11EdgeS004G016082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F02LogArgument = N3.frac (633479339920376773335730404283981) (29059876846670990964320814062500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt7 : (0 : Int) * 29059876846670990964320814062500 < (633479339920376773335730404283981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633479339920376773335730404283980 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F02LogPositive.lo = N3.frac (3388550762973) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082F02LogPositive.hi = N3.frac (847137691211) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G016082F02LogValue.lo = N3.frac (3388550762973) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082F02LogValue.hi = N3.frac (847137691211) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3388550762973 : Int) * 1099511627776 = (3388550762973 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082F02LogPositive.lo = q11EdgeS004G016082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (847137691211 : Int) * 274877906944 = (847137691211 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G016082F02LogPositive.hi = q11EdgeS004G016082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082F02AtanMagnitude : Rat := ((24857935852627066 : Rat) / 3944916357421875)
def q11EdgeS004G016082F02AtanReduced : Rat := ((3944916357421875 : Rat) / 24857935852627066)
def q11EdgeS004G016082F02AtanRatio : Rat := ((-9078270422939566 : Rat) / 103376659767930139)
def q11EdgeS004G016082F02AtanDown : Rat := ((-96556262435 : Rat) / 1099511627776)
def q11EdgeS004G016082F02AtanUp : Rat := ((-48278131217 : Rat) / 549755813888)
def q11EdgeS004G016082F02AtanIndex : Nat := 1
theorem q11EdgeS004G016082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082F02AtanArgument = q11EdgeS004G016082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082F02AtanArgument = N3.frac (24857935852627066) (3944916357421875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (0 : Int) * 3944916357421875 ≤ (24857935852627066 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24857935852627066 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082F02AtanMagnitude = N3.frac (24857935852627066) (3944916357421875) := rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24857935852627066 : Int) * 3944916357421875 = (24857935852627066 : Int) * 3944916357421875 := rfl
  have hBridge11 : q11EdgeS004G016082F02AtanArgument = q11EdgeS004G016082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082F02AtanMagnitude = q11EdgeS004G016082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G016082F02AtanMagnitude = N3.frac (24857935852627066) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (1 : Int) * 3944916357421875 < (24857935852627066 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20913019495205190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24857935852627066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24857935852627066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3944916357421875 * (24857935852627066 : Int) = (3944916357421875 : Int) * 1 * (24857935852627066 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082F02AtanMagnitude) = N3.frac (3944916357421875) (24857935852627066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082F02AtanReduced = N3.frac (3944916357421875) (24857935852627066) := rfl
  have hInt14 : (24857935852627066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24857935852627066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3944916357421875 : Int) * 24857935852627066 = (3944916357421875 : Int) * 24857935852627066 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082F02AtanMagnitude) = q11EdgeS004G016082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082F02AtanIndex_exact : atIdx q11EdgeS004G016082F02AtanReduced = q11EdgeS004G016082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G016082F02AtanReduced = N3.frac (3944916357421875) (24857935852627066) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (24857935852627066 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24857935852627065 rfl
  have hInt12 : (1 : Int) * 24857935852627066 ≤ (3944916357421875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6701395006747934 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (24857935852627066 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24857935852627065 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3944916357421875 : Int) * 8 < (3 : Int) * 24857935852627066 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43014476698506197 rfl
  have hBridge25 : q11EdgeS004G016082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G016082F02AtanIndex]
theorem q11EdgeS004G016082F02AtanRatio_exact : (q11EdgeS004G016082F02AtanReduced - (q11EdgeS004G016082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082F02AtanReduced * ((q11EdgeS004G016082F02AtanIndex : Rat) / 4)) = q11EdgeS004G016082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G016082F02AtanReduced = N3.frac (3944916357421875) (24857935852627066) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G016082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G016082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24857935852627066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49715871705254132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3944916357421875 : Int) * 4 - (1 : Int) * 24857935852627066) * (49715871705254132 : Int) = (-4539135211469783 : Int) * 24857935852627066 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082F02AtanReduced - ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4539135211469783) (49715871705254132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24857935852627066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99431743410508264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3944916357421875 : Int) * (1 : Int) * (99431743410508264 : Int) = (3944916357421875 : Int) * 24857935852627066 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082F02AtanReduced * ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944916357421875) (99431743410508264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99431743410508264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99431743410508264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 99431743410508264 + (3944916357421875 : Int) * 1) * (99431743410508264 : Int) = (103376659767930139 : Int) * 1 * 99431743410508264 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082F02AtanReduced * ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (103376659767930139) (99431743410508264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49715871705254132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (99431743410508264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103376659767930139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103376659767930139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4539135211469783 : Int) * 99431743410508264 * (103376659767930139 : Int) = (-9078270422939566 : Int) * 49715871705254132 * (103376659767930139 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082F02AtanReduced - ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F02AtanReduced * ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9078270422939566) (103376659767930139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082F02AtanRatio = N3.frac (-9078270422939566) (103376659767930139) := rfl
  have hInt35 : (103376659767930139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (103376659767930139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9078270422939566 : Int) * 103376659767930139 = (-9078270422939566 : Int) * 103376659767930139 := rfl
  have hBridge38 : ((q11EdgeS004G016082F02AtanReduced - ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F02AtanReduced * ((q11EdgeS004G016082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082F02AtanDown_exact : rdn q11EdgeS004G016082F02AtanRatio = q11EdgeS004G016082F02AtanDown := by
  have hBridge1 : q11EdgeS004G016082F02AtanRatio = N3.frac (-9078270422939566) (103376659767930139) := rfl
  have hInt2 : 0 < (103376659767930139 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96556262435 : Int) * 103376659767930139 ≤ (-9078270422939566 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88970514495043249 rfl
  have hInt4 : (-9078270422939566 : Int) * 1099511627776 < ((-96556262435 : Int)+1) * 103376659767930139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14406145272886889 rfl
  have hBridge5 : (rdn q11EdgeS004G016082F02AtanRatio) = N3.frac (-96556262435) 1099511627776 := root129_rdn_cert (-96556262435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96556262435 : Int) * 1099511627776 = (-96556262435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082F02AtanRatio) = q11EdgeS004G016082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082F02AtanUp_exact : rup q11EdgeS004G016082F02AtanRatio = q11EdgeS004G016082F02AtanUp := by
  have hBridge1 : q11EdgeS004G016082F02AtanRatio = N3.frac (-9078270422939566) (103376659767930139) := rfl
  have hInt2 : 0 < (103376659767930139 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96556262434 : Int)-1) * 103376659767930139 < (-9078270422939566 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88970514495043248 rfl
  have hInt4 : (-9078270422939566 : Int) * 1099511627776 ≤ (-96556262434 : Int) * 103376659767930139 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14406145272886890 rfl
  have hBridge5 : (rup q11EdgeS004G016082F02AtanRatio) = N3.frac (-96556262434) 1099511627776 := root129_rup_cert (-96556262434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F02AtanUp = N3.frac (-48278131217) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96556262434 : Int) * 549755813888 = (-48278131217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082F02AtanRatio) = q11EdgeS004G016082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082F02AtanH0 : Rat := ((1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G016082F02AtanH1 : Rat := ((491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G016082F02AtanH2 : Rat := ((1217720473677626374759672725488451936421547179864522225899272700407075000893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G016082F02AtanH3 : Rat := ((143826274886190049863426468821934348566973550386799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G016082F02AtanH4 : Rat := ((13214276009422171592604911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G016082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F02AtanP1 : Rat := ((9323111815416592129225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G016082F02AtanP2 : Rat := ((86920413922760464229200757588882219099100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G016082F02AtanP3 : Rat := ((810368738044188941779347567566750921550179213653621665651278265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G016082F02AtanP4 : Rat := ((7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G016082F02AtanP5 : Rat := ((70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G016082F02AtanP6 : Rat := ((656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G016082F02AtanH6_exact : hsum (-q11EdgeS004G016082F02AtanDown ^ 2) 6 0 = q11EdgeS004G016082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge8 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (-9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082F02AtanH5_exact : hsum (-q11EdgeS004G016082F02AtanDown ^ 2) 5 1 = q11EdgeS004G016082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge8 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (-9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9323111815416592129225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH6)) = q11EdgeS004G016082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F02AtanDown ^ 2) 5 0 q11EdgeS004G016082F02AtanH6 q11EdgeS004G016082F02AtanH5 q11EdgeS004G016082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9d7d8183abe6ada : q11EdgeS004G016082F02AtanH4 = N3.frac (13214276009422171592604911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanH4_exact : hsum (-q11EdgeS004G016082F02AtanDown ^ 2) 4 2 = q11EdgeS004G016082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge8 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (-9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F02AtanH4 = N3.frac (13214276009422171592604911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9d7d8183abe6ada
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9323111815416592129225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9323111815416592129225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH5) = N3.frac (-9323111815416592129225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9323111815416592129225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13214276009422171592604911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH5)) = N3.frac (13214276009422171592604911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13214276009422171592604911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13214276009422171592604911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH5)) = q11EdgeS004G016082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F02AtanDown ^ 2) 4 1 q11EdgeS004G016082F02AtanH5 q11EdgeS004G016082F02AtanH4 q11EdgeS004G016082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c13dc515780dcd44 : q11EdgeS004G016082F02AtanH3 = N3.frac (143826274886190049863426468821934348566973550386799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanH3_exact : hsum (-q11EdgeS004G016082F02AtanDown ^ 2) 3 3 = q11EdgeS004G016082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge8 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (-9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F02AtanH3 = N3.frac (143826274886190049863426468821934348566973550386799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c13dc515780dcd44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F02AtanH4 = N3.frac (13214276009422171592604911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9d7d8183abe6ada
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9323111815416592129225 : Int) * (13214276009422171592604911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-123198172795619862676904230996810054137681623975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH4) = N3.frac (-123198172795619862676904230996810054137681623975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-123198172795619862676904230996810054137681623975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143826274886190049863426468821934348566973550386799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH4)) = N3.frac (143826274886190049863426468821934348566973550386799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143826274886190049863426468821934348566973550386799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143826274886190049863426468821934348566973550386799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH4)) = q11EdgeS004G016082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F02AtanDown ^ 2) 3 2 q11EdgeS004G016082F02AtanH4 q11EdgeS004G016082F02AtanH3 q11EdgeS004G016082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_244673508c91517a : q11EdgeS004G016082F02AtanH2 = N3.frac (1217720473677626374759672725488451936421547179864522225899272700407075000893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanH2_exact : hsum (-q11EdgeS004G016082F02AtanDown ^ 2) 2 4 = q11EdgeS004G016082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge8 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (-9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F02AtanH2 = N3.frac (1217720473677626374759672725488451936421547179864522225899272700407075000893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_244673508c91517a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F02AtanH3 = N3.frac (143826274886190049863426468821934348566973550386799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c13dc515780dcd44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9323111815416592129225 : Int) * (143826274886190049863426468821934348566973550386799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1340908442758793128310488505278119009379832134056342415800079417742100775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH3) = N3.frac (-1340908442758793128310488505278119009379832134056342415800079417742100775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1340908442758793128310488505278119009379832134056342415800079417742100775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217720473677626374759672725488451936421547179864522225899272700407075000893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH3)) = N3.frac (1217720473677626374759672725488451936421547179864522225899272700407075000893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217720473677626374759672725488451936421547179864522225899272700407075000893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217720473677626374759672725488451936421547179864522225899272700407075000893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH3)) = q11EdgeS004G016082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F02AtanDown ^ 2) 2 3 q11EdgeS004G016082F02AtanH3 q11EdgeS004G016082F02AtanH2 q11EdgeS004G016082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f4c7814cfe49aa1 : q11EdgeS004G016082F02AtanH1 = N3.frac (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanH1_exact : hsum (-q11EdgeS004G016082F02AtanDown ^ 2) 1 5 = q11EdgeS004G016082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge8 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (-9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F02AtanH1 = N3.frac (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f4c7814cfe49aa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F02AtanH2 = N3.frac (1217720473677626374759672725488451936421547179864522225899272700407075000893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_244673508c91517a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9323111815416592129225 : Int) * (1217720473677626374759672725488451936421547179864522225899272700407075000893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2270588827203713544121552102047957550577349690703556786088032734839374141011632549934256729279585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH2) = N3.frac (-2270588827203713544121552102047957550577349690703556786088032734839374141011632549934256729279585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2270588827203713544121552102047957550577349690703556786088032734839374141011632549934256729279585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH2)) = N3.frac (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH2)) = q11EdgeS004G016082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F02AtanDown ^ 2) 1 4 q11EdgeS004G016082F02AtanH2 q11EdgeS004G016082F02AtanH1 q11EdgeS004G016082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32b92de6725a42ff : q11EdgeS004G016082F02AtanH0 = N3.frac (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanH0_exact : hsum (-q11EdgeS004G016082F02AtanDown ^ 2) 0 6 = q11EdgeS004G016082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge8 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (-9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F02AtanH0 = N3.frac (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32b92de6725a42ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F02AtanH1 = N3.frac (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f4c7814cfe49aa1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9323111815416592129225 : Int) * (491142416470526515489128462023118580922647394973683233071678578672093382514316334505369985353069471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4578975666048622420857642418884951613279728049959343907613951559606213341436366080184178517228368350990542139313234389975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH1) = N3.frac (-4578975666048622420857642418884951613279728049959343907613951559606213341436366080184178517228368350990542139313234389975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4578975666048622420857642418884951613279728049959343907613951559606213341436366080184178517228368350990542139313234389975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH1)) = N3.frac (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F02AtanDown ^ 2)) * q11EdgeS004G016082F02AtanH1)) = q11EdgeS004G016082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F02AtanDown ^ 2) 0 5 q11EdgeS004G016082F02AtanH1 q11EdgeS004G016082F02AtanH0 q11EdgeS004G016082F02AtanH1_exact hBridge33
theorem q11EdgeS004G016082F02AtanP0_exact : (q11EdgeS004G016082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e1f38a619d03c1c : q11EdgeS004G016082F02AtanP1 = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanP1_exact : (q11EdgeS004G016082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G016082F02AtanP1 = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e1f38a619d03c1c
  have hBridge2 : q11EdgeS004G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge10 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9323111815416592129225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02AtanP0 * (q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9323111815416592129225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9323111815416592129225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F02AtanP0 * (q11EdgeS004G016082F02AtanDown ^ 2)) = q11EdgeS004G016082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02AtanDown ^ 2) 0 q11EdgeS004G016082F02AtanP0 q11EdgeS004G016082F02AtanP1 q11EdgeS004G016082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ac90170ce534887 : q11EdgeS004G016082F02AtanP2 = N3.frac (86920413922760464229200757588882219099100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanP2_exact : (q11EdgeS004G016082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G016082F02AtanP2 = N3.frac (86920413922760464229200757588882219099100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ac90170ce534887
  have hBridge2 : q11EdgeS004G016082F02AtanP1 = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e1f38a619d03c1c
  have hBridge3 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge10 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9323111815416592129225 : Int) * (9323111815416592129225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (86920413922760464229200757588882219099100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02AtanP1 * (q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (86920413922760464229200757588882219099100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86920413922760464229200757588882219099100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (86920413922760464229200757588882219099100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F02AtanP1 * (q11EdgeS004G016082F02AtanDown ^ 2)) = q11EdgeS004G016082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02AtanDown ^ 2) 1 q11EdgeS004G016082F02AtanP1 q11EdgeS004G016082F02AtanP2 q11EdgeS004G016082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0cf673d1f51e1b87 : q11EdgeS004G016082F02AtanP3 = N3.frac (810368738044188941779347567566750921550179213653621665651278265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanP3_exact : (q11EdgeS004G016082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G016082F02AtanP3 = N3.frac (810368738044188941779347567566750921550179213653621665651278265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0cf673d1f51e1b87
  have hBridge2 : q11EdgeS004G016082F02AtanP2 = N3.frac (86920413922760464229200757588882219099100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ac90170ce534887
  have hBridge3 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge10 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86920413922760464229200757588882219099100625 : Int) * (9323111815416592129225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (810368738044188941779347567566750921550179213653621665651278265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02AtanP2 * (q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (810368738044188941779347567566750921550179213653621665651278265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (810368738044188941779347567566750921550179213653621665651278265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (810368738044188941779347567566750921550179213653621665651278265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F02AtanP2 * (q11EdgeS004G016082F02AtanDown ^ 2)) = q11EdgeS004G016082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02AtanDown ^ 2) 2 q11EdgeS004G016082F02AtanP2 q11EdgeS004G016082F02AtanP3 q11EdgeS004G016082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e78ba3d871a25e7 : q11EdgeS004G016082F02AtanP4 = N3.frac (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanP4_exact : (q11EdgeS004G016082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G016082F02AtanP4 = N3.frac (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e78ba3d871a25e7
  have hBridge2 : q11EdgeS004G016082F02AtanP3 = N3.frac (810368738044188941779347567566750921550179213653621665651278265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0cf673d1f51e1b87
  have hBridge3 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge10 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (810368738044188941779347567566750921550179213653621665651278265625 : Int) * (9323111815416592129225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02AtanP3 * (q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F02AtanP3 * (q11EdgeS004G016082F02AtanDown ^ 2)) = q11EdgeS004G016082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02AtanDown ^ 2) 3 q11EdgeS004G016082F02AtanP3 q11EdgeS004G016082F02AtanP4 q11EdgeS004G016082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c658da7469aa674 : q11EdgeS004G016082F02AtanP5 = N3.frac (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanP5_exact : (q11EdgeS004G016082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G016082F02AtanP5 = N3.frac (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c658da7469aa674
  have hBridge2 : q11EdgeS004G016082F02AtanP4 = N3.frac (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e78ba3d871a25e7
  have hBridge3 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge10 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7555158356504011153234587363567144281170571260905309564869710509427402918394683875390625 : Int) * (9323111815416592129225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02AtanP4 * (q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F02AtanP4 * (q11EdgeS004G016082F02AtanDown ^ 2)) = q11EdgeS004G016082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02AtanDown ^ 2) 4 q11EdgeS004G016082F02AtanP4 q11EdgeS004G016082F02AtanP5 q11EdgeS004G016082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0466576e7a3edc43 : q11EdgeS004G016082F02AtanP6 = N3.frac (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanP6_exact : (q11EdgeS004G016082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G016082F02AtanP6 = N3.frac (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0466576e7a3edc43
  have hBridge2 : q11EdgeS004G016082F02AtanP5 = N3.frac (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c658da7469aa674
  have hBridge3 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96556262435 : Int) * (-96556262435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9323111815416592129225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F02AtanDown ^ 2) = (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanDown) := pow_two q11EdgeS004G016082F02AtanDown
  have hBridge10 : (q11EdgeS004G016082F02AtanDown ^ 2) = N3.frac (9323111815416592129225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70437586140865947983981214549501687889293750780191369557459442898809119994082679289180343952304130047353515625 : Int) * (9323111815416592129225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F02AtanP5 * (q11EdgeS004G016082F02AtanDown ^ 2)) = N3.frac (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F02AtanP5 * (q11EdgeS004G016082F02AtanDown ^ 2)) = q11EdgeS004G016082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F02AtanDown ^ 2) 5 q11EdgeS004G016082F02AtanP5 q11EdgeS004G016082F02AtanP6 q11EdgeS004G016082F02AtanP5_exact hBridge19
def q11EdgeS004G016082F02AtanSeries : QI := ⟨((-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415 : Rat) / (9009 * 2 ^ 520)), ((-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G016082F02AtanShifted : QI := ⟨((2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082F02AtanPositive : QI := ⟨((20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082F02AtanValue : QI := ⟨((777030565751 : Rat) / 549755813888), ((97128820719 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e691924e849f51d9 : q11EdgeS004G016082F02AtanSeries.lo = N3.frac (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9484a256a2bfbf8 : q11EdgeS004G016082F02AtanSeries.hi = N3.frac (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanSeries_exact : atser q11EdgeS004G016082F02AtanRatio = q11EdgeS004G016082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082F02AtanRatio q11EdgeS004G016082F02AtanDown q11EdgeS004G016082F02AtanUp q11EdgeS004G016082F02AtanH0 q11EdgeS004G016082F02AtanP6 q11EdgeS004G016082F02AtanSeries
    q11EdgeS004G016082F02AtanDown_exact q11EdgeS004G016082F02AtanUp_exact q11EdgeS004G016082F02AtanH0_exact q11EdgeS004G016082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F02AtanDown = N3.frac (-96556262435) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082F02AtanUp = N3.frac (-48278131217) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082F02AtanH0 = N3.frac (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32b92de6725a42ff
  have hBridge7 : q11EdgeS004G016082F02AtanP6 = N3.frac (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0466576e7a3edc43
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-96556262435 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96556262434 rfl
  have hBridge11 : q11EdgeS004G016082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-96556262435 : Int) * (1784920189848179030210694343779202277297206386380692550484032982523062588716234581798160051305907148834090356037800778519593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-172345222276510797247887596401514764781658702335732159721585774937692599756015216025125616114026235128567032692088478750985132497388955 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanH0) = N3.frac (-172345222276510797247887596401514764781658702335732159721585774937692599756015216025125616114026235128567032692088478750985132497388955) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082F02AtanDown) = N3.frac (96556262435) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-96556262435) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (96556262435 : Int) * (656697491599331317968523388160453919084695437224999905201187881070116031345382154882996489133262880309886300386412910525508056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (63408255339271242608283175336656160499866107628744158989456018518347692158485405472248425723934956359045375745121726896973129678699031982421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082F02AtanDown) * q11EdgeS004G016082F02AtanP6) = N3.frac (63408255339271242608283175336656160499866107628744158989456018518347692158485405472248425723934956359045375745121726896973129678699031982421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63408255339271242608283175336656160499866107628744158989456018518347692158485405472248425723934956359045375745121726896973129678699031982421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (63408255339271242608283175336656160499866107628744158989456018518347692158485405472248425723934956359045375745121726896973129678699031982421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082F02AtanDown) * q11EdgeS004G016082F02AtanP6) / (13 : Rat)) = N3.frac (63408255339271242608283175336656160499866107628744158989456018518347692158485405472248425723934956359045375745121726896973129678699031982421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-172345222276510797247887596401514764781658702335732159721585774937692599756015216025125616114026235128567032692088478750985132497388955 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (63408255339271242608283175336656160499866107628744158989456018518347692158485405472248425723934956359045375745121726896973129678699031982421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanH0) - (((-q11EdgeS004G016082F02AtanDown) * q11EdgeS004G016082F02AtanP6) / (13 : Rat))) = N3.frac (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-172345222276510797247887596401514764781658702335732159721585774937692599756015216025125616114026235128567032692088478750985132497388955 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (63408255339271242608283175336656160499866107628744158989456018518347692158485405472248425723934956359045375745121726896973129678699031982421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2708583658264807460927976623335770327784484660515788875128834983928896678440313406107193160184239844126870270245533974912256791143279972992094844003877246559665 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanH0) + (((-q11EdgeS004G016082F02AtanDown) * q11EdgeS004G016082F02AtanP6) / (13 : Rat))) = N3.frac (-2708583658264807460927976623335770327784484660515788875128834983928896678440313406107193160184239844126870270245533974912256791143279972992094844003877246559665) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-48278131217 : Int) * 1099511627776 - (-96556262435 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G016082F02AtanUp - q11EdgeS004G016082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2708583658264807460927976623335770327784484660515788875128834983928896678440313406107193160184239844126870270245533974912256791143279972992094844003877246559665 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanH0) + (((-q11EdgeS004G016082F02AtanDown) * q11EdgeS004G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F02AtanUp - q11EdgeS004G016082F02AtanDown)) = N3.frac (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082F02AtanSeries.lo = N3.frac (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e691924e849f51d9
  have hBridge53 : q11EdgeS004G016082F02AtanSeries.hi = N3.frac (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9484a256a2bfbf8
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanH0) - (((-q11EdgeS004G016082F02AtanDown) * q11EdgeS004G016082F02AtanP6) / (13 : Rat))) = q11EdgeS004G016082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082F02AtanDown * q11EdgeS004G016082F02AtanH0) + (((-q11EdgeS004G016082F02AtanDown) * q11EdgeS004G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F02AtanUp - q11EdgeS004G016082F02AtanDown)) = q11EdgeS004G016082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b2e641906b97d2d6 : q11EdgeS004G016082F02AtanShifted.lo = N3.frac (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae65d7b25430d6ae : q11EdgeS004G016082F02AtanShifted.hi = N3.frac (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanShifted_exact : atanS q11EdgeS004G016082F02AtanReduced = q11EdgeS004G016082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082F02AtanReduced q11EdgeS004G016082F02AtanRatio q11EdgeS004G016082F02AtanIndex q11EdgeS004G016082F02AtanSeries q11EdgeS004G016082F02AtanShifted
    q11EdgeS004G016082F02AtanIndex_exact q11EdgeS004G016082F02AtanRatio_exact q11EdgeS004G016082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082F02AtanSeries.lo = N3.frac (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e691924e849f51d9
  have hBridge9 : q11EdgeS004G016082F02AtanSeries.hi = N3.frac (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9484a256a2bfbf8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2708583658264895344769876853278025408265501265954241689554008423333256064481979836008524820956224380444923644095047611803039529856759177749829520862204883278415 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G016082F02AtanSeries.lo) = N3.frac (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2708583658236683628238179849323253518341278025267299754461566258830806533391048432112165891712576006444371271077355094089784038877614882179200135841552878364081 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G016082F02AtanSeries.hi) = N3.frac (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082F02AtanShifted.lo = N3.frac (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e641906b97d2d6
  have hBridge21 : q11EdgeS004G016082F02AtanShifted.hi = N3.frac (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae65d7b25430d6ae
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G016082F02AtanSeries.lo) = q11EdgeS004G016082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G016082F02AtanSeries.hi) = q11EdgeS004G016082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5a712aa6d3cf966d : q11EdgeS004G016082F02AtanPositive.lo = N3.frac (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_149c1e30da3585ac : q11EdgeS004G016082F02AtanPositive.hi = N3.frac (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F02AtanPositive_exact : atanP q11EdgeS004G016082F02AtanMagnitude = q11EdgeS004G016082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082F02AtanMagnitude q11EdgeS004G016082F02AtanReduced q11EdgeS004G016082F02AtanShifted q11EdgeS004G016082F02AtanPositive
    q11EdgeS004G016082F02AtanReduced_exact q11EdgeS004G016082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F02AtanMagnitude = N3.frac (24857935852627066) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (1 : Int) * 3944916357421875 < (24857935852627066 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20913019495205190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082F02AtanShifted.lo = N3.frac (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e641906b97d2d6
  have hBridge24 : q11EdgeS004G016082F02AtanShifted.hi = N3.frac (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae65d7b25430d6ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2320654112063495406993666737068159735716157297840462841044174745712233454979206347892420283643071354133961917171010834400109820160015945119324948676794131456357206230975504283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F02AtanShifted.hi) = N3.frac (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2320654112050043012225170239878214251151139986274173794476819347953062651182358944747506854486349353356657976960472179214865282115815931662653321150252682787666773004926722149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F02AtanShifted.lo) = N3.frac (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082F02AtanPositive.lo = N3.frac (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a712aa6d3cf966d
  have hBridge46 : q11EdgeS004G016082F02AtanPositive.hi = N3.frac (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_149c1e30da3585ac
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F02AtanShifted.hi) = q11EdgeS004G016082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F02AtanShifted.lo) = q11EdgeS004G016082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082F02AtanValue_exact : atanI q11EdgeS004G016082F02AtanArgument = q11EdgeS004G016082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082F02AtanArgument q11EdgeS004G016082F02AtanMagnitude q11EdgeS004G016082F02AtanPositive q11EdgeS004G016082F02AtanValue
    q11EdgeS004G016082F02AtanMagnitude_exact q11EdgeS004G016082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F02AtanArgument = N3.frac (24857935852627066) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (0 : Int) * 3944916357421875 ≤ (24857935852627066 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24857935852627066 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F02AtanPositive.lo = N3.frac (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a712aa6d3cf966d
  have hBridge10 : q11EdgeS004G016082F02AtanPositive.hi = N3.frac (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_149c1e30da3585ac
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1554061131502 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12422346491993692456662386453335703557031662647272313281682643577743986842887459600083038868661837634740485473496872686901099379259191050123105419273048489672957197164899991552 rfl
  have hInt13 : (20840718866397001522979301890797238721213275516091463716843607580960383699205495304716185664056815997352714908826842260010119395299716150287778823301820812687127713501170507877 : Int) * 1099511627776 < ((1554061131502 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2322641501274478596812026536024216824128201449128672062544842389845047843017396932388651262220197641145683595155721652959919752851749702885612933253295702327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G016082F02AtanPositive.lo) = N3.frac (1554061131502) 1099511627776 := root129_rdn_cert (1554061131502 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1554061131504 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12468423049181880462738455484239333553227641402977529228704924820050375513244958702859683272153270018662158781469758156426375966944342463725040227788226086813317128443444330495 rfl
  have hInt17 : (20840718866410453917821523327953525061045664892604552365316762299201559429723480137699044266643062280792377299691791091574794778687179135443755546488916965120861738489851010971 : Int) * 1099511627776 ≤ (1554061131504 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2276564944086290590735957505120586827932222693423456115522561147538659172659897829612006858728765257224010287182836183434643165166598289283678124738118105186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G016082F02AtanPositive.hi) = N3.frac (1554061131504) 1099511627776 := root129_rup_cert (1554061131504 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082F02AtanValue.lo = N3.frac (777030565751) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G016082F02AtanValue.hi = N3.frac (97128820719) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1554061131502 : Int) * 549755813888 = (777030565751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082F02AtanPositive.lo) = q11EdgeS004G016082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554061131504 : Int) * 68719476736 = (97128820719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082F02AtanPositive.hi) = q11EdgeS004G016082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082F02 : EV := ⟨⟨((3879859298037 : Rat) / 1099511627776), ((3879859302353 : Rat) / 1099511627776)⟩, ⟨((3388550762973 : Rat) / 2199023255552), ((847137691211 : Rat) / 549755813888)⟩, ⟨((777030565751 : Rat) / 549755813888), ((97128820719 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G016082F02AtU_exact : edge q11EdgeS004G016082F02U q11EdgeS004G016082Y = q11EdgeS004G016082F02 := by
  refine q11Edge082_exact q11EdgeS004G016082F02U q11EdgeS004G016082Y q11EdgeS004G016082F02LogArgument q11EdgeS004G016082F02AtanArgument q11EdgeS004G016082F02LogValue q11EdgeS004G016082F02AtanValue q11EdgeS004G016082F02
    q11EdgeS004G016082F02LogArgument_exact q11EdgeS004G016082F02AtanArgument_exact q11EdgeS004G016082F02LogValue_exact q11EdgeS004G016082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F02U = N3.frac (12428967926313533) (2695360683038125) := rfl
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
  have hInt18 : (0 : Int) * 2695360683038125 ≤ (12428967926313533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12428967926313533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082F02LogValue.lo = N3.frac (3388550762973) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082F02LogValue.hi = N3.frac (847137691211) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3388550762973 : Int) * (2199023255552 : Int) = (3388550762973 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.lo) = N3.frac (3388550762973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (847137691211 : Int) * (549755813888 : Int) = (847137691211 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.hi) = N3.frac (847137691211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082F02AtanValue.lo = N3.frac (777030565751) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G016082F02AtanValue.hi = N3.frac (97128820719) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3388550762973 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1189527507421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.lo) - (1 : Rat)) = N3.frac (1189527507421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12428967926313533 : Int) * (1189527507421 : Int) * (5927160824101360023633920000 : Int) = (14784599237203292106830228393 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.lo) - (1 : Rat))) = N3.frac (14784599237203292106830228393) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (777030565751 : Int) * (4741728659281088018907136 : Int) = (4904512942476629854453125 : Int) * 8625154185722 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.lo) = N3.frac (4904512942476629854453125) (4741728659281088018907136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14784599237203292106830228393 : Int) * 4741728659281088018907136 + (4904512942476629854453125 : Int) * 5927160824101360023633920000) * (5927160824101360023633920000 : Int) = (20915240415299079424896634643 : Int) * 5927160824101360023633920000 * 4741728659281088018907136 := rfl
  have hBridge57 : ((q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.lo)) = N3.frac (20915240415299079424896634643) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((847137691211 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (297381877323 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.hi) - (1 : Rat)) = N3.frac (297381877323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1481790206025340005908480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12428967926313533 : Int) * (297381877323 : Int) * (1481790206025340005908480000 : Int) = (3696149815114472774240712159 : Int) * 2695360683038125 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.hi) - (1 : Rat))) = N3.frac (3696149815114472774240712159) (1481790206025340005908480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (592716082410136002363392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (97128820719 : Int) * (592716082410136002363392 : Int) = (613064117810367715078125 : Int) * 8625154185722 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.hi) = N3.frac (613064117810367715078125) (592716082410136002363392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1481790206025340005908480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (592716082410136002363392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1481790206025340005908480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3696149815114472774240712159 : Int) * 592716082410136002363392 + (613064117810367715078125 : Int) * 1481790206025340005908480000) * (1481790206025340005908480000 : Int) = (5228810109640392061936024659 : Int) * 1481790206025340005908480000 * 592716082410136002363392 := rfl
  have hBridge77 : ((q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.hi)) = N3.frac (5228810109640392061936024659) (1481790206025340005908480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3879859298037 : Int) * 5927160824101360023633920000 ≤ (20915240415299079424896634643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1563939709094115806667603968 rfl
  have hInt80 : (20915240415299079424896634643 : Int) * 1099511627776 < ((3879859298037 : Int)+1) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4363221115007244216966316031 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.lo))) = N3.frac (3879859298037) 1099511627776 := root129_rdn_cert (3879859298037 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1481790206025340005908480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3879859302353 : Int)-1) * 1481790206025340005908480000 < (5228810109640392061936024659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810483860436712030820368383 rfl
  have hInt84 : (5228810109640392061936024659 : Int) * 1099511627776 ≤ (3879859302353 : Int) * 1481790206025340005908480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671306345588627975088111616 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.hi))) = N3.frac (3879859302353) 1099511627776 := root129_rup_cert (3879859302353 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082F02.g.lo = N3.frac (3879859298037) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3879859298037 : Int) * 1099511627776 = (3879859298037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.lo))) = q11EdgeS004G016082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082F02.g.hi = N3.frac (3879859302353) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3879859302353 : Int) * 1099511627776 = (3879859302353 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F02AtanValue.hi))) = q11EdgeS004G016082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082F02.l.lo = N3.frac (3388550762973) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3388550762973 : Int) * 2199023255552 = (3388550762973 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.lo) = q11EdgeS004G016082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082F02.l.hi = N3.frac (847137691211) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (847137691211 : Int) * 549755813888 = (847137691211 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F02LogValue.hi) = q11EdgeS004G016082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082F02.a.lo = N3.frac (777030565751) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (777030565751 : Int) * 549755813888 = (777030565751 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G016082F02AtanValue.lo = q11EdgeS004G016082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082F02.a.hi = N3.frac (97128820719) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (97128820719 : Int) * 68719476736 = (97128820719 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G016082F02AtanValue.hi = q11EdgeS004G016082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082F02_exact : edge (q11EdgeS004G016082X + frequencyEdge 2) q11EdgeS004G016082Y = q11EdgeS004G016082F02 := by
  rw [q11EdgeS004G016082F02U_exact]
  exact q11EdgeS004G016082F02AtU_exact

end Li2Lean.P0.Q11Data
end
