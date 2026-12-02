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
def q11EdgeS004G016082P02U : Rat := ((4342885877199158 : Rat) / 2695360683038125)
def q11EdgeS004G016082P02LogArgument : Rat := ((91004996036558274865487912151481 : Rat) / 29059876846670990964320814062500)
def q11EdgeS004G016082P02AtanArgument : Rat := ((8685771754398316 : Rat) / 3944916357421875)
theorem q11EdgeS004G016082P02U_exact : q11EdgeS004G016082X - pinnedEdge 2 = q11EdgeS004G016082P02U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (16 : Int) * 5390721366076250) * (2695360683038125 : Int) = (4342885877199158 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 2) = N3.frac (4342885877199158) (2695360683038125) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P02U = N3.frac (4342885877199158) (2695360683038125) := rfl
  have hInt9 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4342885877199158 : Int) * 2695360683038125 = (4342885877199158 : Int) * 2695360683038125 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 2) = q11EdgeS004G016082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P02LogArgument_exact : q11EdgeS004G016082P02U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P02LogArgument := by
  have hBridge1 : q11EdgeS004G016082P02U = N3.frac (4342885877199158) (2695360683038125) := rfl
  have hInt2 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4342885877199158 : Int) * (4342885877199158 : Int) * (7264969211667747741080203515625 : Int) = (18860657742375900060022795908964 : Int) * 2695360683038125 * 2695360683038125 := rfl
  have hBridge6 : (q11EdgeS004G016082P02U * q11EdgeS004G016082P02U) = N3.frac (18860657742375900060022795908964) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02U ^ 2) = (q11EdgeS004G016082P02U * q11EdgeS004G016082P02U) := pow_two q11EdgeS004G016082P02U
  have hBridge8 : (q11EdgeS004G016082P02U ^ 2) = N3.frac (18860657742375900060022795908964) (7264969211667747741080203515625) := hBridge7.trans hBridge6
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
  have hInt20 : ((18860657742375900060022795908964 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 7264969211667747741080203515625) * (29059876846670990964320814062500 : Int) = (91004996036558274865487912151481 : Int) * 7264969211667747741080203515625 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P02U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (91004996036558274865487912151481) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P02LogArgument = N3.frac (91004996036558274865487912151481) (29059876846670990964320814062500) := rfl
  have hInt23 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91004996036558274865487912151481 : Int) * 29059876846670990964320814062500 = (91004996036558274865487912151481 : Int) * 29059876846670990964320814062500 := rfl
  have hBridge26 : ((q11EdgeS004G016082P02U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P02AtanArgument_exact : q11EdgeS004G016082P02U / q11EdgeS004G016082Y = q11EdgeS004G016082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P02U = N3.frac (4342885877199158) (2695360683038125) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4342885877199158 : Int) * 8625154185722 * (3944916357421875 : Int) = (8685771754398316 : Int) * 2695360683038125 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P02U / q11EdgeS004G016082Y) = N3.frac (8685771754398316) (3944916357421875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P02AtanArgument = N3.frac (8685771754398316) (3944916357421875) := rfl
  have hInt10 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8685771754398316 : Int) * 3944916357421875 = (8685771754398316 : Int) * 3944916357421875 := rfl
  have hBridge13 : (q11EdgeS004G016082P02U / q11EdgeS004G016082Y) = q11EdgeS004G016082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P02LogK : Int := 2
def q11EdgeS004G016082P02LogDown : Rat := ((860817923075 : Rat) / 1099511627776)
def q11EdgeS004G016082P02LogUp : Rat := ((215204480769 : Rat) / 274877906944)
def q11EdgeS004G016082P02LogY : Rat := ((-238693704701 : Rat) / 1960329550851)
theorem q11EdgeS004G016082P02LogK_exact : logRed q11EdgeS004G016082P02LogArgument = q11EdgeS004G016082P02LogK := by
  have hBridge1 : q11EdgeS004G016082P02LogArgument = N3.frac (91004996036558274865487912151481) (29059876846670990964320814062500) := rfl
  have hInt2 : (29059876846670990964320814062500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8294572199597653607332370669421 : Int) * 91004996036558274865487912151481 + (-25975592193048261304898442197129 : Int) * 29059876846670990964320814062500 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P02LogArgument.num = (91004996036558274865487912151481 : Int) ∧ q11EdgeS004G016082P02LogArgument.den = (29059876846670990964320814062500 : Nat) := N3.canonical hInt2 (8294572199597653607332370669421) (-25975592193048261304898442197129) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 106 ≤ 91004996036558274865487912151481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91004996036558274865487912151481 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91004996036558274865487912151481 = 106 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 29059876846670990964320814062500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (29059876846670990964320814062500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 29059876846670990964320814062500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91004996036558274865487912151481 : Int) * 1 * (116239507386683963857283256250000 : Int) = (91004996036558274865487912151481 : Int) * 29059876846670990964320814062500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P02LogArgument / pow2z (2 : Int)) = N3.frac (91004996036558274865487912151481) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (116239507386683963857283256250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116239507386683963857283256249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91004996036558274865487912151481 : Int) * 3 ≤ (4 : Int) * 116239507386683963857283256250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191943041437061030832669288545557 rfl
  have hBridge42 : (q11EdgeS004G016082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (116239507386683963857283256250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116239507386683963857283256249999 rfl
  have hInt45 : (2 : Int) * 116239507386683963857283256250000 ≤ (91004996036558274865487912151481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40535973336306896881897223954443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (106 : Int) - 104 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91004996036558274865487912151481 : Int) - (Nat.log2 29059876846670990964320814062500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G016082P02LogDown_exact : rdn (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK) = q11EdgeS004G016082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogArgument = N3.frac (91004996036558274865487912151481) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91004996036558274865487912151481 : Int) * 1 * (116239507386683963857283256250000 : Int) = (91004996036558274865487912151481 : Int) * 29059876846670990964320814062500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK) = N3.frac (91004996036558274865487912151481) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (116239507386683963857283256250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (860817923075 : Int) * 116239507386683963857283256250000 ≤ (91004996036558274865487912151481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38206523000103377028551630386256 rfl
  have hInt18 : (91004996036558274865487912151481 : Int) * 1099511627776 < ((860817923075 : Int)+1) * 116239507386683963857283256250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78032984386580586828731625863743 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK)) = N3.frac (860817923075) 1099511627776 := root129_rdn_cert (860817923075 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P02LogDown = N3.frac (860817923075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (860817923075 : Int) * 1099511627776 = (860817923075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK)) = q11EdgeS004G016082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P02LogUp_exact : rup (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK) = q11EdgeS004G016082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogArgument = N3.frac (91004996036558274865487912151481) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91004996036558274865487912151481 : Int) * 1 * (116239507386683963857283256250000 : Int) = (91004996036558274865487912151481 : Int) * 29059876846670990964320814062500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK) = N3.frac (91004996036558274865487912151481) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (116239507386683963857283256250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((860817923076 : Int)-1) * 116239507386683963857283256250000 < (91004996036558274865487912151481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38206523000103377028551630386255 rfl
  have hInt18 : (91004996036558274865487912151481 : Int) * 1099511627776 ≤ (860817923076 : Int) * 116239507386683963857283256250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78032984386580586828731625863744 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK)) = N3.frac (860817923076) 1099511627776 := root129_rup_cert (860817923076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P02LogUp = N3.frac (215204480769) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (860817923076 : Int) * 274877906944 = (215204480769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P02LogArgument / pow2z q11EdgeS004G016082P02LogK)) = q11EdgeS004G016082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P02LogY_exact : logCoordinate q11EdgeS004G016082P02LogDown = q11EdgeS004G016082P02LogY := by
  have hBridge1 : q11EdgeS004G016082P02LogDown = N3.frac (860817923075) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((860817923075 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-238693704701 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P02LogDown - (1 : Rat)) = N3.frac (-238693704701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((860817923075 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1960329550851 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P02LogDown + (1 : Rat)) = N3.frac (1960329550851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-238693704701 : Int) * 1099511627776 * (1960329550851 : Int) = (-238693704701 : Int) * 1099511627776 * (1960329550851 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P02LogDown - (1 : Rat)) / (q11EdgeS004G016082P02LogDown + (1 : Rat))) = N3.frac (-238693704701) (1960329550851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P02LogDown = ((q11EdgeS004G016082P02LogDown - (1 : Rat)) / (q11EdgeS004G016082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P02LogDown = N3.frac (-238693704701) (1960329550851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt23 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-238693704701 : Int) * 1960329550851 = (-238693704701 : Int) * 1960329550851 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P02LogDown = q11EdgeS004G016082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P02LogH0 : Rat := ((46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916 : Rat) / 46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055)
def q11EdgeS004G016082P02LogH1 : Rat := ((4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461 : Rat) / 11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055)
def q11EdgeS004G016082P02LogH2 : Rat := ((630950533011425200783732869708143212223581344048137413596856221526173673376 : Rat) / 3121312199100977273278548432104301431726866717599509048564712760696416593055)
def q11EdgeS004G016082P02LogH3 : Rat := ((23477420649837512679634341988805080880572618222753 : Rat) / 162446003758936197424103010786997321449872648172411)
def q11EdgeS004G016082P02LogH4 : Rat := ((4753842621034612338728980 : Rat) / 42271811427336517343066211)
def q11EdgeS004G016082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P02LogP1 : Rat := ((56974684663888189499401 : Rat) / 3842891947939683394824201)
def q11EdgeS004G016082P02LogP2 : Rat := ((3246114692549496056868508485360572198979358801 : Rat) / 14767818523539654311282091889727029222715695288401)
def q11EdgeS004G016082P02LogP3 : Rat := ((184946360990821898343418954135723216869387385491303163519592153578201 : Rat) / 56751130892745041332337244220078207849579394865445619064812959285389392601)
def q11EdgeS004G016082P02LogP4 : Rat := ((10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601 : Rat) / 218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801)
def q11EdgeS004G016082P02LogP5 : Rat := ((600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001 : Rat) / 838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001)
def q11EdgeS004G016082P02LogP6 : Rat := ((34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401 : Rat) / 3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201)
theorem q11EdgeS004G016082P02LogH6_exact : hsum (q11EdgeS004G016082P02LogY ^ 2) 6 0 = q11EdgeS004G016082P02LogH6 := by
  have hBridge1 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt2 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge6 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge8 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P02LogH5_exact : hsum (q11EdgeS004G016082P02LogY ^ 2) 5 1 = q11EdgeS004G016082P02LogH5 := by
  have hBridge1 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt2 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge6 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge8 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56974684663888189499401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3842891947939683394824201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH6)) = q11EdgeS004G016082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 5 0 q11EdgeS004G016082P02LogH6 q11EdgeS004G016082P02LogH5 q11EdgeS004G016082P02LogH6_exact hBridge32
theorem q11EdgeS004G016082P02LogH4_exact : hsum (q11EdgeS004G016082P02LogY ^ 2) 4 2 = q11EdgeS004G016082P02LogH4 := by
  have hBridge1 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt2 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge6 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge8 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogH4 = N3.frac (4753842621034612338728980) (42271811427336517343066211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42271811427336517343066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56974684663888189499401 : Int) * (1 : Int) * (42271811427336517343066211 : Int) = (56974684663888189499401 : Int) * 3842891947939683394824201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH5) = N3.frac (56974684663888189499401) (42271811427336517343066211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42271811427336517343066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42271811427336517343066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42271811427336517343066211 + (56974684663888189499401 : Int) * 9) * (42271811427336517343066211 : Int) = (4753842621034612338728980 : Int) * 9 * 42271811427336517343066211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH5)) = N3.frac (4753842621034612338728980) (42271811427336517343066211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42271811427336517343066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42271811427336517343066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4753842621034612338728980 : Int) * 42271811427336517343066211 = (4753842621034612338728980 : Int) * 42271811427336517343066211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH5)) = q11EdgeS004G016082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 4 1 q11EdgeS004G016082P02LogH5 q11EdgeS004G016082P02LogH4 q11EdgeS004G016082P02LogH5_exact hBridge32
theorem q11EdgeS004G016082P02LogH3_exact : hsum (q11EdgeS004G016082P02LogY ^ 2) 3 3 = q11EdgeS004G016082P02LogH3 := by
  have hBridge1 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt2 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge6 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge8 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogH3 = N3.frac (23477420649837512679634341988805080880572618222753) (162446003758936197424103010786997321449872648172411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P02LogH4 = N3.frac (4753842621034612338728980) (42271811427336517343066211) := rfl
  have hInt19 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42271811427336517343066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162446003758936197424103010786997321449872648172411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56974684663888189499401 : Int) * (4753842621034612338728980 : Int) * (162446003758936197424103010786997321449872648172411 : Int) = (270848684275198761905340447805463530590811340980 : Int) * 3842891947939683394824201 * 42271811427336517343066211 := rfl
  have hBridge23 : ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH4) = N3.frac (270848684275198761905340447805463530590811340980) (162446003758936197424103010786997321449872648172411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162446003758936197424103010786997321449872648172411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162446003758936197424103010786997321449872648172411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162446003758936197424103010786997321449872648172411 + (270848684275198761905340447805463530590811340980 : Int) * 7) * (162446003758936197424103010786997321449872648172411 : Int) = (23477420649837512679634341988805080880572618222753 : Int) * 7 * 162446003758936197424103010786997321449872648172411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH4)) = N3.frac (23477420649837512679634341988805080880572618222753) (162446003758936197424103010786997321449872648172411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162446003758936197424103010786997321449872648172411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162446003758936197424103010786997321449872648172411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23477420649837512679634341988805080880572618222753 : Int) * 162446003758936197424103010786997321449872648172411 = (23477420649837512679634341988805080880572618222753 : Int) * 162446003758936197424103010786997321449872648172411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH4)) = q11EdgeS004G016082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 3 2 q11EdgeS004G016082P02LogH4 q11EdgeS004G016082P02LogH3 q11EdgeS004G016082P02LogH4_exact hBridge32
theorem q11EdgeS004G016082P02LogH2_exact : hsum (q11EdgeS004G016082P02LogY ^ 2) 2 4 = q11EdgeS004G016082P02LogH2 := by
  have hBridge1 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt2 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge6 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge8 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogH2 = N3.frac (630950533011425200783732869708143212223581344048137413596856221526173673376) (3121312199100977273278548432104301431726866717599509048564712760696416593055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P02LogH3 = N3.frac (23477420649837512679634341988805080880572618222753) (162446003758936197424103010786997321449872648172411) := rfl
  have hInt19 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162446003758936197424103010786997321449872648172411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (624262439820195454655709686420860286345373343519901809712942552139283318611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56974684663888189499401 : Int) * (23477420649837512679634341988805080880572618222753 : Int) * (624262439820195454655709686420860286345373343519901809712942552139283318611 : Int) = (1337618638245949225604636657456585175641600105647120776782733877378070953 : Int) * 3842891947939683394824201 * 162446003758936197424103010786997321449872648172411 := rfl
  have hBridge23 : ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH3) = N3.frac (1337618638245949225604636657456585175641600105647120776782733877378070953) (624262439820195454655709686420860286345373343519901809712942552139283318611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (624262439820195454655709686420860286345373343519901809712942552139283318611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3121312199100977273278548432104301431726866717599509048564712760696416593055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 624262439820195454655709686420860286345373343519901809712942552139283318611 + (1337618638245949225604636657456585175641600105647120776782733877378070953 : Int) * 5) * (3121312199100977273278548432104301431726866717599509048564712760696416593055 : Int) = (630950533011425200783732869708143212223581344048137413596856221526173673376 : Int) * 5 * 624262439820195454655709686420860286345373343519901809712942552139283318611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH3)) = N3.frac (630950533011425200783732869708143212223581344048137413596856221526173673376) (3121312199100977273278548432104301431726866717599509048564712760696416593055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3121312199100977273278548432104301431726866717599509048564712760696416593055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3121312199100977273278548432104301431726866717599509048564712760696416593055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (630950533011425200783732869708143212223581344048137413596856221526173673376 : Int) * 3121312199100977273278548432104301431726866717599509048564712760696416593055 = (630950533011425200783732869708143212223581344048137413596856221526173673376 : Int) * 3121312199100977273278548432104301431726866717599509048564712760696416593055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH3)) = q11EdgeS004G016082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 2 3 q11EdgeS004G016082P02LogH3 q11EdgeS004G016082P02LogH2 q11EdgeS004G016082P02LogH3_exact hBridge32
theorem q11EdgeS004G016082P02LogH1_exact : hsum (q11EdgeS004G016082P02LogY ^ 2) 1 5 = q11EdgeS004G016082P02LogH1 := by
  have hBridge1 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt2 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge6 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge8 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogH1 = N3.frac (4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461) (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P02LogH2 = N3.frac (630950533011425200783732869708143212223581344048137413596856221526173673376) (3121312199100977273278548432104301431726866717599509048564712760696416593055) := rfl
  have hInt19 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3121312199100977273278548432104301431726866717599509048564712760696416593055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56974684663888189499401 : Int) * (630950533011425200783732869708143212223581344048137413596856221526173673376 : Int) * (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) = (35948207656838126228926852585747183970092619006310419850230809749832468259794663187462814721647776 : Int) * 3842891947939683394824201 * 3121312199100977273278548432104301431726866717599509048564712760696416593055 := rfl
  have hBridge23 : ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH2) = N3.frac (35948207656838126228926852585747183970092619006310419850230809749832468259794663187462814721647776) (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 + (35948207656838126228926852585747183970092619006310419850230809749832468259794663187462814721647776 : Int) * 3) * (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) = (4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461 : Int) * 3 * 11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH2)) = N3.frac (4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461) (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461 : Int) * 11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 = (4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461 : Int) * 11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH2)) = q11EdgeS004G016082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 1 4 q11EdgeS004G016082P02LogH2 q11EdgeS004G016082P02LogH1 q11EdgeS004G016082P02LogH2_exact hBridge32
theorem q11EdgeS004G016082P02LogH0_exact : hsum (q11EdgeS004G016082P02LogY ^ 2) 0 6 = q11EdgeS004G016082P02LogH0 := by
  have hBridge1 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt2 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge6 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge8 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P02LogH0 = N3.frac (46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916) (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P02LogH1 = N3.frac (4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461) (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055) := rfl
  have hInt19 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56974684663888189499401 : Int) * (4034236713300521941852110441340938085213541899092455498647973492233042638310007662508658308415822461 : Int) * (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) = (229849364599777942277187940718455348681318545691204369177369779469520497435135833711096188639618523174047624459983281845861 : Int) * 3842891947939683394824201 * 11994865516931051446869550766265572703730347840258435236393228047449630510150638997963586481082524055 := rfl
  have hBridge23 : ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH1) = N3.frac (229849364599777942277187940718455348681318545691204369177369779469520497435135833711096188639618523174047624459983281845861) (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 + (229849364599777942277187940718455348681318545691204369177369779469520497435135833711096188639618523174047624459983281845861 : Int) * 1) * (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) = (46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916 : Int) * 1 * 46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH1)) = N3.frac (46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916) (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916 : Int) * 46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 = (46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916 : Int) * 46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P02LogY ^ 2) * q11EdgeS004G016082P02LogH1)) = q11EdgeS004G016082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 0 5 q11EdgeS004G016082P02LogH1 q11EdgeS004G016082P02LogH0 q11EdgeS004G016082P02LogH1_exact hBridge32
theorem q11EdgeS004G016082P02LogP0_exact : (q11EdgeS004G016082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P02LogP0 := by
  have hBridge1 : q11EdgeS004G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P02LogP1_exact : (q11EdgeS004G016082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P02LogP1 := by
  have hBridge1 : q11EdgeS004G016082P02LogP1 = N3.frac (56974684663888189499401) (3842891947939683394824201) := rfl
  have hBridge2 : q11EdgeS004G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt4 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge8 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge10 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56974684663888189499401 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1 * 3842891947939683394824201 := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogP0 * (q11EdgeS004G016082P02LogY ^ 2)) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56974684663888189499401 : Int) * 3842891947939683394824201 = (56974684663888189499401 : Int) * 3842891947939683394824201 := rfl
  have hBridge19 : (q11EdgeS004G016082P02LogP0 * (q11EdgeS004G016082P02LogY ^ 2)) = q11EdgeS004G016082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 0 q11EdgeS004G016082P02LogP0 q11EdgeS004G016082P02LogP1 q11EdgeS004G016082P02LogP0_exact hBridge19
theorem q11EdgeS004G016082P02LogP2_exact : (q11EdgeS004G016082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P02LogP2 := by
  have hBridge1 : q11EdgeS004G016082P02LogP2 = N3.frac (3246114692549496056868508485360572198979358801) (14767818523539654311282091889727029222715695288401) := rfl
  have hBridge2 : q11EdgeS004G016082P02LogP1 = N3.frac (56974684663888189499401) (3842891947939683394824201) := rfl
  have hBridge3 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt4 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge8 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge10 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge9.trans hBridge8
  have hInt11 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14767818523539654311282091889727029222715695288401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56974684663888189499401 : Int) * (56974684663888189499401 : Int) * (14767818523539654311282091889727029222715695288401 : Int) = (3246114692549496056868508485360572198979358801 : Int) * 3842891947939683394824201 * 3842891947939683394824201 := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogP1 * (q11EdgeS004G016082P02LogY ^ 2)) = N3.frac (3246114692549496056868508485360572198979358801) (14767818523539654311282091889727029222715695288401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14767818523539654311282091889727029222715695288401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14767818523539654311282091889727029222715695288401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3246114692549496056868508485360572198979358801 : Int) * 14767818523539654311282091889727029222715695288401 = (3246114692549496056868508485360572198979358801 : Int) * 14767818523539654311282091889727029222715695288401 := rfl
  have hBridge19 : (q11EdgeS004G016082P02LogP1 * (q11EdgeS004G016082P02LogY ^ 2)) = q11EdgeS004G016082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 1 q11EdgeS004G016082P02LogP1 q11EdgeS004G016082P02LogP2 q11EdgeS004G016082P02LogP1_exact hBridge19
theorem q11EdgeS004G016082P02LogP3_exact : (q11EdgeS004G016082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P02LogP3 := by
  have hBridge1 : q11EdgeS004G016082P02LogP3 = N3.frac (184946360990821898343418954135723216869387385491303163519592153578201) (56751130892745041332337244220078207849579394865445619064812959285389392601) := rfl
  have hBridge2 : q11EdgeS004G016082P02LogP2 = N3.frac (3246114692549496056868508485360572198979358801) (14767818523539654311282091889727029222715695288401) := rfl
  have hBridge3 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt4 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge8 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge10 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge9.trans hBridge8
  have hInt11 : (14767818523539654311282091889727029222715695288401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56751130892745041332337244220078207849579394865445619064812959285389392601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3246114692549496056868508485360572198979358801 : Int) * (56974684663888189499401 : Int) * (56751130892745041332337244220078207849579394865445619064812959285389392601 : Int) = (184946360990821898343418954135723216869387385491303163519592153578201 : Int) * 14767818523539654311282091889727029222715695288401 * 3842891947939683394824201 := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogP2 * (q11EdgeS004G016082P02LogY ^ 2)) = N3.frac (184946360990821898343418954135723216869387385491303163519592153578201) (56751130892745041332337244220078207849579394865445619064812959285389392601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56751130892745041332337244220078207849579394865445619064812959285389392601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56751130892745041332337244220078207849579394865445619064812959285389392601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184946360990821898343418954135723216869387385491303163519592153578201 : Int) * 56751130892745041332337244220078207849579394865445619064812959285389392601 = (184946360990821898343418954135723216869387385491303163519592153578201 : Int) * 56751130892745041332337244220078207849579394865445619064812959285389392601 := rfl
  have hBridge19 : (q11EdgeS004G016082P02LogP2 * (q11EdgeS004G016082P02LogY ^ 2)) = q11EdgeS004G016082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 2 q11EdgeS004G016082P02LogP2 q11EdgeS004G016082P02LogP3 q11EdgeS004G016082P02LogP2_exact hBridge19
theorem q11EdgeS004G016082P02LogP4_exact : (q11EdgeS004G016082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P02LogP4 := by
  have hBridge1 : q11EdgeS004G016082P02LogP4 = N3.frac (10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601) (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801) := rfl
  have hBridge2 : q11EdgeS004G016082P02LogP3 = N3.frac (184946360990821898343418954135723216869387385491303163519592153578201) (56751130892745041332337244220078207849579394865445619064812959285389392601) := rfl
  have hBridge3 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt4 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge8 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge10 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge9.trans hBridge8
  have hInt11 : (56751130892745041332337244220078207849579394865445619064812959285389392601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184946360990821898343418954135723216869387385491303163519592153578201 : Int) * (56974684663888189499401 : Int) * (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 : Int) = (10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601 : Int) * 56751130892745041332337244220078207849579394865445619064812959285389392601 * 3842891947939683394824201 := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogP3 * (q11EdgeS004G016082P02LogY ^ 2)) = N3.frac (10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601) (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601 : Int) * 218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 = (10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601 : Int) * 218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 := rfl
  have hBridge19 : (q11EdgeS004G016082P02LogP3 * (q11EdgeS004G016082P02LogY ^ 2)) = q11EdgeS004G016082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 3 q11EdgeS004G016082P02LogP3 q11EdgeS004G016082P02LogP4 q11EdgeS004G016082P02LogP3_exact hBridge19
theorem q11EdgeS004G016082P02LogP5_exact : (q11EdgeS004G016082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P02LogP5 := by
  have hBridge1 : q11EdgeS004G016082P02LogP5 = N3.frac (600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001) (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001) := rfl
  have hBridge2 : q11EdgeS004G016082P02LogP4 = N3.frac (10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601) (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801) := rfl
  have hBridge3 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt4 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge8 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge10 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge9.trans hBridge8
  have hInt11 : (218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10537260597185709311095811729425279776637931328959333610784152939732663285973572857096157601 : Int) * (56974684663888189499401 : Int) * (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 : Int) = (600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001 : Int) * 218088463944200935397628195750283140067824506186517004298058691771811463820920709053883390565136801 * 3842891947939683394824201 := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogP4 * (q11EdgeS004G016082P02LogY ^ 2)) = N3.frac (600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001) (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001 : Int) * 838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 = (600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001 : Int) * 838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 := rfl
  have hBridge19 : (q11EdgeS004G016082P02LogP4 * (q11EdgeS004G016082P02LogY ^ 2)) = q11EdgeS004G016082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 4 q11EdgeS004G016082P02LogP4 q11EdgeS004G016082P02LogP5 q11EdgeS004G016082P02LogP4_exact hBridge19
theorem q11EdgeS004G016082P02LogP6_exact : (q11EdgeS004G016082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P02LogP6 := by
  have hBridge1 : q11EdgeS004G016082P02LogP6 = N3.frac (34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401) (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201) := rfl
  have hBridge2 : q11EdgeS004G016082P02LogP5 = N3.frac (600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001) (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001) := rfl
  have hBridge3 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hInt4 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge8 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge10 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge9.trans hBridge8
  have hInt11 : (838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (600357099745869937464539097726475287089203195098352965746940895072881864814106681211246900566785210993152791097001 : Int) * (56974684663888189499401 : Int) * (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 : Int) = (34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401 : Int) * 838090402029703740160494728012595059624898822718907712292335455804195316474497984617068231061126334165636618625158910521001 * 3842891947939683394824201 := rfl
  have hBridge15 : (q11EdgeS004G016082P02LogP5 * (q11EdgeS004G016082P02LogY ^ 2)) = N3.frac (34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401) (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401 : Int) * 3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 = (34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401 : Int) * 3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 := rfl
  have hBridge19 : (q11EdgeS004G016082P02LogP5 * (q11EdgeS004G016082P02LogY ^ 2)) = q11EdgeS004G016082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02LogY ^ 2) 5 q11EdgeS004G016082P02LogP5 q11EdgeS004G016082P02LogP6 q11EdgeS004G016082P02LogP5_exact hBridge19
def q11EdgeS004G016082P02LogPositive : QI := ⟨((156894260083 : Rat) / 137438953472), ((39223565021 : Rat) / 34359738368)⟩
theorem q11EdgeS004G016082P02LogPositive_exact : logPos q11EdgeS004G016082P02LogArgument q11EdgeS004G016082P02LogK = q11EdgeS004G016082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P02LogArgument q11EdgeS004G016082P02LogK q11EdgeS004G016082P02LogDown q11EdgeS004G016082P02LogUp q11EdgeS004G016082P02LogY q11EdgeS004G016082P02LogH0 q11EdgeS004G016082P02LogP6 q11EdgeS004G016082P02LogPositive
    q11EdgeS004G016082P02LogDown_exact q11EdgeS004G016082P02LogUp_exact q11EdgeS004G016082P02LogY_exact q11EdgeS004G016082P02LogH0_exact q11EdgeS004G016082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P02LogDown = N3.frac (860817923075) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082P02LogUp = N3.frac (215204480769) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G016082P02LogY = N3.frac (-238693704701) (1960329550851) := rfl
  have hBridge7 : q11EdgeS004G016082P02LogH0 = N3.frac (46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916) (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055) := rfl
  have hBridge8 : q11EdgeS004G016082P02LogP6 = N3.frac (34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401) (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (860817923075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860817923074 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1960329550851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1960329550850 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-238693704701 : Int) * 1 < (0 : Int) * 1960329550851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238693704700 rfl
  have hBridge16 : q11EdgeS004G016082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082P02LogY) = N3.frac (238693704701) (1960329550851) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-238693704701) (1960329550851))
  have hInt18 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-238693704701 : Int) * (46324821476233483651104397981411183628050753795231128545255819848700262903532524987649848897001566902284061648843723360500916 : Int) * (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 : Int) = (-11057443257774618036345224484297341552172832446639354019024264377467315052156857369150996704608162574508087133627982861908741011144006116 : Int) * 1960329550851 * 46094972111633705708827210040692728279369435249539924176078450069230742406097389153938752708361948379110014024383740078655055 := rfl
  have hBridge22 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0) = N3.frac (-11057443257774618036345224484297341552172832446639354019024264377467315052156857369150996704608162574508087133627982861908741011144006116) (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11057443257774618036345224484297341552172832446639354019024264377467315052156857369150996704608162574508087133627982861908741011144006116 : Int) * (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 : Int) = (-22114886515549236072690448968594683104345664893278708038048528754934630104313714738301993409216325149016174267255965723817482022288012232 : Int) * 1 * 90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) = N3.frac (-22114886515549236072690448968594683104345664893278708038048528754934630104313714738301993409216325149016174267255965723817482022288012232) (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6313615462319673766285858385790318979841658462279239490433771398320252524377961885053137039866020473968325806224449184321066979044978755983358214812505216516051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238693704701 : Int) * (34205156443747407995538765281674353864768617495124684638389173611282793784077041086971911817936730244932227104649844359558814247822396401 : Int) * (6313615462319673766285858385790318979841658462279239490433771398320252524377961885053137039866020473968325806224449184321066979044978755983358214812505216516051 : Int) = (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101 : Int) * 1960329550851 * 3220690857605480592007397124627348512286510642214937245581417574575900347170643165385595348559061833427223594103288350542473122814138127167713545201 := rfl
  have hBridge32 : ((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) = N3.frac (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101) (6313615462319673766285858385790318979841658462279239490433771398320252524377961885053137039866020473968325806224449184321066979044978755983358214812505216516051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1960329550851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-238693704701 : Int) * (-238693704701 : Int) * (3842891947939683394824201 : Int) = (56974684663888189499401 : Int) * 1960329550851 * 1960329550851 := rfl
  have hBridge37 : (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) = N3.frac (56974684663888189499401) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082P02LogY ^ 2) = (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogY) := pow_two q11EdgeS004G016082P02LogY
  have hBridge39 : (q11EdgeS004G016082P02LogY ^ 2) = N3.frac (56974684663888189499401) (3842891947939683394824201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3842891947939683394824201 - (56974684663888189499401 : Int) * 1) * (3842891947939683394824201 : Int) = (3785917263275795205324800 : Int) * 1 * 3842891947939683394824201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2)) = N3.frac (3785917263275795205324800) (3842891947939683394824201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6313615462319673766285858385790318979841658462279239490433771398320252524377961885053137039866020473968325806224449184321066979044978755983358214812505216516051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3842891947939683394824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6220009850991577681344160582870274065065885340888293535904425047738784192704197858561469033891183396044452562178861971542003382936323685781115334605977472204800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3785917263275795205324800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101 : Int) * 3842891947939683394824201 * (6220009850991577681344160582870274065065885340888293535904425047738784192704197858561469033891183396044452562178861971542003382936323685781115334605977472204800 : Int) = (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101 : Int) * 6313615462319673766285858385790318979841658462279239490433771398320252524377961885053137039866020473968325806224449184321066979044978755983358214812505216516051 * (3785917263275795205324800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))) = N3.frac (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101) (6220009850991577681344160582870274065065885340888293535904425047738784192704197858561469033891183396044452562178861971542003382936323685781115334605977472204800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6220009850991577681344160582870274065065885340888293535904425047738784192704197858561469033891183396044452562178861971542003382936323685781115334605977472204800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101 : Int) * (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 : Int) = (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101 : Int) * 1 * 6220009850991577681344160582870274065065885340888293535904425047738784192704197858561469033891183396044452562178861971542003382936323685781115334605977472204800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2)))) = N3.frac (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101) (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G016082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((215204480769 : Int) * 1099511627776 - (860817923075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G016082P02LogUp - q11EdgeS004G016082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (860817923075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (860817923075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (860817923075 : Int) = (1 : Int) * 1099511627776 * (860817923075 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082P02LogUp - q11EdgeS004G016082P02LogDown) / q11EdgeS004G016082P02LogDown) = N3.frac (1) (860817923075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22114886515549236072690448968594683104345664893278708038048528754934630104313714738301993409216325149016174267255965723817482022288012232 : Int) * 3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 - (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101 : Int) * 90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805) * (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 : Int) = (-761137551231827741341904860175872248783743493420510381599158424763020313711691835179627712271110452616709587125583257620920400952205139993807940331617131298861 : Int) * 90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 * 3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) = N3.frac (-761137551231827741341904860175872248783743493420510381599158424763020313711691835179627712271110452616709587125583257620920400952205139993807940331617131298861) (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (59318636426845337689820867375090351725252965363390860899967432477367250372926691613783541048919519386715436574734325137538942174304234369097855897960448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-761137551231827741341904860175872248783743493420510381599158424763020313711691835179627712271110452616709587125583257620920400952205139993807940331617131298861 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400) * (59318636426845337689820867375090351725252965363390860899967432477367250372926691613783541048919519386715436574734325137538942174304234369097855897960448000000000000000000000 : Int) = (67715544510613820511303056456547965074257700465287333212279559940216209571559486305607491094491545217715999740579098079267135502483167176111579043358708840841904562291112007 : Int) * 3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) + ((q11EdgeS004G016082P02LogK : Rat) * L2.lo)) = N3.frac (67715544510613820511303056456547965074257700465287333212279559940216209571559486305607491094491545217715999740579098079267135502483167176111579043358708840841904562291112007) (59318636426845337689820867375090351725252965363390860899967432477367250372926691613783541048919519386715436574734325137538942174304234369097855897960448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22114886515549236072690448968594683104345664893278708038048528754934630104313714738301993409216325149016174267255965723817482022288012232 : Int) * 3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 + (8164555511435351121921296365542129308242058472073313782251416374286956941298763601047517577752001964185348418275558173566142074711430518834459181101 : Int) * 90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805) * (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 : Int) = (-253712517071832876773011385977343218684219744934675421551670599066172493654372640432343395023005139153735194399070853594789761535024285281461693097982737645553 : Int) * 90361335976088273344017959245038613460798071052228126664484464262755331116026173923904513994346338057959981263536488150457391380310701805 * 3110004925495788840672080291435137032532942670444146767952212523869392096352098929280734516945591698022226281089430985771001691468161842890557667302988736102400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) = N3.frac (-253712517071832876773011385977343218684219744934675421551670599066172493654372640432343395023005139153735194399070853594789761535024285281461693097982737645553) (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (860817923075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-253712517071832876773011385977343218684219744934675421551670599066172493654372640432343395023005139153735194399070853594789761535024285281461693097982737645553 : Int) * 860817923075 + (1 : Int) * 1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800) * (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 : Int) = (-253712517070628593868683109041130534839350774826332922741165432367256633985167726324631833796196732640528916655807673502269307409925134469395073325640331689969 : Int) * 1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 * 860817923075 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) + ((q11EdgeS004G016082P02LogUp - q11EdgeS004G016082P02LogDown) / q11EdgeS004G016082P02LogDown)) = N3.frac (-253712517070628593868683109041130534839350774826332922741165432367256633985167726324631833796196732640528916655807673502269307409925134469395073325640331689969) (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19772878808948445896606955791696783908417655121130286966655810825789083457642230537927847016306506462238478858244775045846314058101411456365951965986816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-253712517070628593868683109041130534839350774826332922741165432367256633985167726324631833796196732640528916655807673502269307409925134469395073325640331689969 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800) * (19772878808948445896606955791696783908417655121130286966655810825789083457642230537927847016306506462238478858244775045846314058101411456365951965986816000000000000000000000 : Int) = (22571848170331394402599851158476093122051731463615661767073889447503066467777704091853491618920026006471461699110189042971532981346118124644492334277328071527272295952188051 : Int) * 1036668308498596280224026763811712344177647556814715589317404174623130698784032976426911505648530566007408760363143661923667230489387280963519222434329578700800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) + ((q11EdgeS004G016082P02LogUp - q11EdgeS004G016082P02LogDown) / q11EdgeS004G016082P02LogDown)) + ((q11EdgeS004G016082P02LogK : Rat) * L2.hi)) = N3.frac (22571848170331394402599851158476093122051731463615661767073889447503066467777704091853491618920026006471461699110189042971532981346118124644492334277328071527272295952188051) (19772878808948445896606955791696783908417655121130286966655810825789083457642230537927847016306506462238478858244775045846314058101411456365951965986816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (59318636426845337689820867375090351725252965363390860899967432477367250372926691613783541048919519386715436574734325137538942174304234369097855897960448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1255154080664 : Int) * 59318636426845337689820867375090351725252965363390860899967432477367250372926691613783541048919519386715436574734325137538942174304234369097855897960448000000000000000000000 ≤ (67715544510613820511303056456547965074257700465287333212279559940216209571559486305607491094491545217715999740579098079267135502483167176111579043358708840841904562291112007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24061381523379830358478418971188899964017629189479522769698702473809575127354113892737103042888299105254851964806913188138298458964165506926537786147123556741350793708306432 rfl
  have hInt115 : (67715544510613820511303056456547965074257700465287333212279559940216209571559486305607491094491545217715999740579098079267135502483167176111579043358708840841904562291112007 : Int) * 1099511627776 < ((1255154080664 : Int)+1) * 59318636426845337689820867375090351725252965363390860899967432477367250372926691613783541048919519386715436574734325137538942174304234369097855897960448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35257254903465507331342448403901451761235336173911338130268730003557675245572577721046438006031220281460584609927411949400643715340068862171318111813324443258649206291693567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) + ((q11EdgeS004G016082P02LogK : Rat) * L2.lo))) = N3.frac (1255154080664) 1099511627776 := root129_rdn_cert (1255154080664 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19772878808948445896606955791696783908417655121130286966655810825789083457642230537927847016306506462238478858244775045846314058101411456365951965986816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1255154080672 : Int)-1) * 19772878808948445896606955791696783908417655121130286966655810825789083457642230537927847016306506462238478858244775045846314058101411456365951965986816000000000000000000000 < (22571848170331394402599851158476093122051731463615661767073889447503066467777704091853491618920026006471461699110189042971532981346118124644492334277328071527272295952188051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9014711368531518680252706450748930571470703915573278568179525313158239295219771745407808973031054796992334066277641599720206684128557360491810750496584499579099823866904575 rfl
  have hInt119 : (22571848170331394402599851158476093122051731463615661767073889447503066467777704091853491618920026006471461699110189042971532981346118124644492334277328071527272295952188051 : Int) * 1099511627776 ≤ (1255154080672 : Int) * 19772878808948445896606955791696783908417655121130286966655810825789083457642230537927847016306506462238478858244775045846314058101411456365951965986816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10758167440416927216354249340947853336946951205557008398476285512630844162422458792520038043275451665246144791967133446126107373972854095874141215490231500420900176133095424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) + ((q11EdgeS004G016082P02LogUp - q11EdgeS004G016082P02LogDown) / q11EdgeS004G016082P02LogDown)) + ((q11EdgeS004G016082P02LogK : Rat) * L2.hi))) = N3.frac (1255154080672) 1099511627776 := root129_rup_cert (1255154080672 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082P02LogPositive.lo = N3.frac (156894260083) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G016082P02LogPositive.hi = N3.frac (39223565021) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1255154080664 : Int) * 137438953472 = (156894260083 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) + ((q11EdgeS004G016082P02LogK : Rat) * L2.lo))) = q11EdgeS004G016082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1255154080672 : Int) * 34359738368 = (39223565021 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082P02LogY * q11EdgeS004G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P02LogY) * q11EdgeS004G016082P02LogP6) / ((1 : Rat) - (q11EdgeS004G016082P02LogY ^ 2))))) + ((q11EdgeS004G016082P02LogUp - q11EdgeS004G016082P02LogDown) / q11EdgeS004G016082P02LogDown)) + ((q11EdgeS004G016082P02LogK : Rat) * L2.hi))) = q11EdgeS004G016082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082P02LogValue : QI := ⟨((156894260083 : Rat) / 137438953472), ((39223565021 : Rat) / 34359738368)⟩
theorem q11EdgeS004G016082P02LogValue_exact : logI q11EdgeS004G016082P02LogArgument = q11EdgeS004G016082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P02LogArgument q11EdgeS004G016082P02LogK q11EdgeS004G016082P02LogPositive q11EdgeS004G016082P02LogValue q11EdgeS004G016082P02LogK_exact q11EdgeS004G016082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P02LogArgument = N3.frac (91004996036558274865487912151481) (29059876846670990964320814062500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt7 : (0 : Int) * 29059876846670990964320814062500 < (91004996036558274865487912151481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91004996036558274865487912151480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P02LogPositive.lo = N3.frac (156894260083) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G016082P02LogPositive.hi = N3.frac (39223565021) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G016082P02LogValue.lo = N3.frac (156894260083) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G016082P02LogValue.hi = N3.frac (39223565021) (34359738368) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (156894260083 : Int) * 137438953472 = (156894260083 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G016082P02LogPositive.lo = q11EdgeS004G016082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39223565021 : Int) * 34359738368 = (39223565021 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G016082P02LogPositive.hi = q11EdgeS004G016082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P02AtanMagnitude : Rat := ((8685771754398316 : Rat) / 3944916357421875)
def q11EdgeS004G016082P02AtanReduced : Rat := ((3944916357421875 : Rat) / 8685771754398316)
def q11EdgeS004G016082P02AtanRatio : Rat := ((-795939039554566 : Rat) / 21316459866218507)
def q11EdgeS004G016082P02AtanDown : Rat := ((-41054857819 : Rat) / 1099511627776)
def q11EdgeS004G016082P02AtanUp : Rat := ((-20527428909 : Rat) / 549755813888)
def q11EdgeS004G016082P02AtanIndex : Nat := 2
theorem q11EdgeS004G016082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P02AtanArgument = q11EdgeS004G016082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P02AtanArgument = N3.frac (8685771754398316) (3944916357421875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (0 : Int) * 3944916357421875 ≤ (8685771754398316 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8685771754398316 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P02AtanMagnitude = N3.frac (8685771754398316) (3944916357421875) := rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8685771754398316 : Int) * 3944916357421875 = (8685771754398316 : Int) * 3944916357421875 := rfl
  have hBridge11 : q11EdgeS004G016082P02AtanArgument = q11EdgeS004G016082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P02AtanMagnitude = q11EdgeS004G016082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P02AtanMagnitude = N3.frac (8685771754398316) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (1 : Int) * 3944916357421875 < (8685771754398316 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4740855396976440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3944916357421875 * (8685771754398316 : Int) = (3944916357421875 : Int) * 1 * (8685771754398316 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P02AtanMagnitude) = N3.frac (3944916357421875) (8685771754398316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P02AtanReduced = N3.frac (3944916357421875) (8685771754398316) := rfl
  have hInt14 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3944916357421875 : Int) * 8685771754398316 = (3944916357421875 : Int) * 8685771754398316 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P02AtanMagnitude) = q11EdgeS004G016082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P02AtanIndex_exact : atIdx q11EdgeS004G016082P02AtanReduced = q11EdgeS004G016082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P02AtanReduced = N3.frac (3944916357421875) (8685771754398316) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8685771754398316 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685771754398315 rfl
  have hInt12 : (1 : Int) * 8685771754398316 ≤ (3944916357421875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22873559104976684 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8685771754398316 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685771754398315 rfl
  have hInt24 : (3 : Int) * 8685771754398316 ≤ (3944916357421875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5502015596180052 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8685771754398316 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685771754398315 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3944916357421875 : Int) * 8 < (5 : Int) * 8685771754398316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11869527912616579 rfl
  have hBridge37 : q11EdgeS004G016082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G016082P02AtanIndex]
theorem q11EdgeS004G016082P02AtanRatio_exact : (q11EdgeS004G016082P02AtanReduced - (q11EdgeS004G016082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P02AtanReduced * ((q11EdgeS004G016082P02AtanIndex : Rat) / 4)) = q11EdgeS004G016082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P02AtanReduced = N3.frac (3944916357421875) (8685771754398316) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G016082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3944916357421875 : Int) * 2 - (1 : Int) * 8685771754398316) * (8685771754398316 : Int) = (-397969519777283 : Int) * 8685771754398316 * 2 := rfl
  have hBridge16 : (q11EdgeS004G016082P02AtanReduced - ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-397969519777283) (8685771754398316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17371543508796632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3944916357421875 : Int) * (1 : Int) * (17371543508796632 : Int) = (3944916357421875 : Int) * 8685771754398316 * 2 := rfl
  have hBridge22 : (q11EdgeS004G016082P02AtanReduced * ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944916357421875) (17371543508796632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17371543508796632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17371543508796632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 17371543508796632 + (3944916357421875 : Int) * 1) * (17371543508796632 : Int) = (21316459866218507 : Int) * 1 * 17371543508796632 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P02AtanReduced * ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21316459866218507) (17371543508796632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8685771754398316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17371543508796632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21316459866218507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21316459866218507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-397969519777283 : Int) * 17371543508796632 * (21316459866218507 : Int) = (-795939039554566 : Int) * 8685771754398316 * (21316459866218507 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P02AtanReduced - ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P02AtanReduced * ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-795939039554566) (21316459866218507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P02AtanRatio = N3.frac (-795939039554566) (21316459866218507) := rfl
  have hInt35 : (21316459866218507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21316459866218507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-795939039554566 : Int) * 21316459866218507 = (-795939039554566 : Int) * 21316459866218507 := rfl
  have hBridge38 : ((q11EdgeS004G016082P02AtanReduced - ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P02AtanReduced * ((q11EdgeS004G016082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P02AtanDown_exact : rdn q11EdgeS004G016082P02AtanRatio = q11EdgeS004G016082P02AtanDown := by
  have hBridge1 : q11EdgeS004G016082P02AtanRatio = N3.frac (-795939039554566) (21316459866218507) := rfl
  have hInt2 : 0 < (21316459866218507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-41054857819 : Int) * 21316459866218507 ≤ (-795939039554566 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20913653438231017 rfl
  have hInt4 : (-795939039554566 : Int) * 1099511627776 < ((-41054857819 : Int)+1) * 21316459866218507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402806427987489 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P02AtanRatio) = N3.frac (-41054857819) 1099511627776 := root129_rdn_cert (-41054857819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41054857819 : Int) * 1099511627776 = (-41054857819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P02AtanRatio) = q11EdgeS004G016082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P02AtanUp_exact : rup q11EdgeS004G016082P02AtanRatio = q11EdgeS004G016082P02AtanUp := by
  have hBridge1 : q11EdgeS004G016082P02AtanRatio = N3.frac (-795939039554566) (21316459866218507) := rfl
  have hInt2 : 0 < (21316459866218507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-41054857818 : Int)-1) * 21316459866218507 < (-795939039554566 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20913653438231016 rfl
  have hInt4 : (-795939039554566 : Int) * 1099511627776 ≤ (-41054857818 : Int) * 21316459866218507 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402806427987490 rfl
  have hBridge5 : (rup q11EdgeS004G016082P02AtanRatio) = N3.frac (-41054857818) 1099511627776 := root129_rup_cert (-41054857818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P02AtanUp = N3.frac (-20527428909) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41054857818 : Int) * 549755813888 = (-20527428909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P02AtanRatio) = q11EdgeS004G016082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P02AtanH0 : Rat := ((8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G016082P02AtanH1 : Rat := ((2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G016082P02AtanH2 : Rat := ((1223206971971508882006113955635520385199822747333607572380597966575409598893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G016082P02AtanH3 : Rat := ((144531942323564053320895095669526059271843084068175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G016082P02AtanH4 : Rat := ((13283014503606076172837087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G016082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P02AtanP1 : Rat := ((1685501350538305436761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G016082P02AtanP2 : Rat := ((2840914802666451581035782997946450970171121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G016082P02AtanP3 : Rat := ((4788365736658567623195600987077316489411416432101187472813979081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G016082P02AtanP4 : Rat := ((8070796916009363527205874530917111161162740671427174576332932063397130172904022396641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G016082P02AtanP5 : Rat := ((13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G016082P02AtanP6 : Rat := ((22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G016082P02AtanH6_exact : hsum (-q11EdgeS004G016082P02AtanDown ^ 2) 6 0 = q11EdgeS004G016082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge8 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (-1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P02AtanH5_exact : hsum (-q11EdgeS004G016082P02AtanDown ^ 2) 5 1 = q11EdgeS004G016082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge8 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (-1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1685501350538305436761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH6)) = q11EdgeS004G016082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P02AtanDown ^ 2) 5 0 q11EdgeS004G016082P02AtanH6 q11EdgeS004G016082P02AtanH5 q11EdgeS004G016082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae2afcb004c5d879 : q11EdgeS004G016082P02AtanH4 = N3.frac (13283014503606076172837087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanH4_exact : hsum (-q11EdgeS004G016082P02AtanDown ^ 2) 4 2 = q11EdgeS004G016082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge8 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (-1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P02AtanH4 = N3.frac (13283014503606076172837087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae2afcb004c5d879
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1685501350538305436761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1685501350538305436761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH5) = N3.frac (-1685501350538305436761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1685501350538305436761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283014503606076172837087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH5)) = N3.frac (13283014503606076172837087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283014503606076172837087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283014503606076172837087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH5)) = q11EdgeS004G016082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P02AtanDown ^ 2) 4 1 q11EdgeS004G016082P02AtanH5 q11EdgeS004G016082P02AtanH4 q11EdgeS004G016082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8f47ef204b4aca4b : q11EdgeS004G016082P02AtanH3 = N3.frac (144531942323564053320895095669526059271843084068175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanH3_exact : hsum (-q11EdgeS004G016082P02AtanDown ^ 2) 3 3 = q11EdgeS004G016082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge8 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (-1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P02AtanH3 = N3.frac (144531942323564053320895095669526059271843084068175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f47ef204b4aca4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P02AtanH4 = N3.frac (13283014503606076172837087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae2afcb004c5d879
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1685501350538305436761 : Int) * (13283014503606076172837087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-22388538885047940181386109912279953442033955207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH4) = N3.frac (-22388538885047940181386109912279953442033955207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-22388538885047940181386109912279953442033955207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144531942323564053320895095669526059271843084068175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH4)) = N3.frac (144531942323564053320895095669526059271843084068175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144531942323564053320895095669526059271843084068175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144531942323564053320895095669526059271843084068175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH4)) = q11EdgeS004G016082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P02AtanDown ^ 2) 3 2 q11EdgeS004G016082P02AtanH4 q11EdgeS004G016082P02AtanH3 q11EdgeS004G016082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84a682344f18a81e : q11EdgeS004G016082P02AtanH2 = N3.frac (1223206971971508882006113955635520385199822747333607572380597966575409598893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanH2_exact : hsum (-q11EdgeS004G016082P02AtanDown ^ 2) 2 4 = q11EdgeS004G016082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge8 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (-1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P02AtanH2 = N3.frac (1223206971971508882006113955635520385199822747333607572380597966575409598893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84a682344f18a81e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P02AtanH3 = N3.frac (144531942323564053320895095669526059271843084068175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f47ef204b4aca4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1685501350538305436761 : Int) * (144531942323564053320895095669526059271843084068175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-243608783982291679022242475864429253724718640239273119535026184075181175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH3) = N3.frac (-243608783982291679022242475864429253724718640239273119535026184075181175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-243608783982291679022242475864429253724718640239273119535026184075181175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223206971971508882006113955635520385199822747333607572380597966575409598893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH3)) = N3.frac (1223206971971508882006113955635520385199822747333607572380597966575409598893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223206971971508882006113955635520385199822747333607572380597966575409598893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223206971971508882006113955635520385199822747333607572380597966575409598893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH3)) = q11EdgeS004G016082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P02AtanDown ^ 2) 2 3 q11EdgeS004G016082P02AtanH3 q11EdgeS004G016082P02AtanH2 q11EdgeS004G016082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3235f1c9a3ff237 : q11EdgeS004G016082P02AtanH1 = N3.frac (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanH1_exact : hsum (-q11EdgeS004G016082P02AtanDown ^ 2) 1 5 = q11EdgeS004G016082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge8 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (-1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P02AtanH1 = N3.frac (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3235f1c9a3ff237
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P02AtanH2 = N3.frac (1223206971971508882006113955635520385199822747333607572380597966575409598893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84a682344f18a81e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1685501350538305436761 : Int) * (1223206971971508882006113955635520385199822747333607572380597966575409598893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2061717003245849345454519154454001703967537438672014007880921158894222464656834349124568187105573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH2) = N3.frac (-2061717003245849345454519154454001703967537438672014007880921158894222464656834349124568187105573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2061717003245849345454519154454001703967537438672014007880921158894222464656834349124568187105573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH2)) = N3.frac (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH2)) = q11EdgeS004G016082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P02AtanDown ^ 2) 1 4 q11EdgeS004G016082P02AtanH2 q11EdgeS004G016082P02AtanH1 q11EdgeS004G016082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d0a000156c29b3f : q11EdgeS004G016082P02AtanH0 = N3.frac (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanH0_exact : hsum (-q11EdgeS004G016082P02AtanDown ^ 2) 0 6 = q11EdgeS004G016082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge8 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (-1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P02AtanH0 = N3.frac (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d0a000156c29b3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P02AtanH1 = N3.frac (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3235f1c9a3ff237
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1685501350538305436761 : Int) * (2465003309485405295820795551471378690662156185883261935280952135875769560811983000927396642224639707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4154766407219043114532951812000919026793583007484809232255544672934772081784046394910061951571826946955523982152498069027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH1) = N3.frac (-4154766407219043114532951812000919026793583007484809232255544672934772081784046394910061951571826946955523982152498069027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4154766407219043114532951812000919026793583007484809232255544672934772081784046394910061951571826946955523982152498069027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH1)) = N3.frac (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P02AtanDown ^ 2)) * q11EdgeS004G016082P02AtanH1)) = q11EdgeS004G016082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P02AtanDown ^ 2) 0 5 q11EdgeS004G016082P02AtanH1 q11EdgeS004G016082P02AtanH0 q11EdgeS004G016082P02AtanH1_exact hBridge33
theorem q11EdgeS004G016082P02AtanP0_exact : (q11EdgeS004G016082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6768f2c5431e7017 : q11EdgeS004G016082P02AtanP1 = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanP1_exact : (q11EdgeS004G016082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P02AtanP1 = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6768f2c5431e7017
  have hBridge2 : q11EdgeS004G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge10 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1685501350538305436761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02AtanP0 * (q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1685501350538305436761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1685501350538305436761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P02AtanP0 * (q11EdgeS004G016082P02AtanDown ^ 2)) = q11EdgeS004G016082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02AtanDown ^ 2) 0 q11EdgeS004G016082P02AtanP0 q11EdgeS004G016082P02AtanP1 q11EdgeS004G016082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_018958ca99974be1 : q11EdgeS004G016082P02AtanP2 = N3.frac (2840914802666451581035782997946450970171121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanP2_exact : (q11EdgeS004G016082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P02AtanP2 = N3.frac (2840914802666451581035782997946450970171121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_018958ca99974be1
  have hBridge2 : q11EdgeS004G016082P02AtanP1 = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6768f2c5431e7017
  have hBridge3 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge10 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1685501350538305436761 : Int) * (1685501350538305436761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2840914802666451581035782997946450970171121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02AtanP1 * (q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (2840914802666451581035782997946450970171121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2840914802666451581035782997946450970171121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2840914802666451581035782997946450970171121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P02AtanP1 * (q11EdgeS004G016082P02AtanDown ^ 2)) = q11EdgeS004G016082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02AtanDown ^ 2) 1 q11EdgeS004G016082P02AtanP1 q11EdgeS004G016082P02AtanP2 q11EdgeS004G016082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8bd2d7bd2c6cc5c : q11EdgeS004G016082P02AtanP3 = N3.frac (4788365736658567623195600987077316489411416432101187472813979081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanP3_exact : (q11EdgeS004G016082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P02AtanP3 = N3.frac (4788365736658567623195600987077316489411416432101187472813979081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8bd2d7bd2c6cc5c
  have hBridge2 : q11EdgeS004G016082P02AtanP2 = N3.frac (2840914802666451581035782997946450970171121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_018958ca99974be1
  have hBridge3 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge10 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2840914802666451581035782997946450970171121 : Int) * (1685501350538305436761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4788365736658567623195600987077316489411416432101187472813979081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02AtanP2 * (q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (4788365736658567623195600987077316489411416432101187472813979081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4788365736658567623195600987077316489411416432101187472813979081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4788365736658567623195600987077316489411416432101187472813979081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P02AtanP2 * (q11EdgeS004G016082P02AtanDown ^ 2)) = q11EdgeS004G016082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02AtanDown ^ 2) 2 q11EdgeS004G016082P02AtanP2 q11EdgeS004G016082P02AtanP3 q11EdgeS004G016082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e52df4c8c4274b9 : q11EdgeS004G016082P02AtanP4 = N3.frac (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanP4_exact : (q11EdgeS004G016082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P02AtanP4 = N3.frac (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e52df4c8c4274b9
  have hBridge2 : q11EdgeS004G016082P02AtanP3 = N3.frac (4788365736658567623195600987077316489411416432101187472813979081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8bd2d7bd2c6cc5c
  have hBridge3 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge10 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4788365736658567623195600987077316489411416432101187472813979081 : Int) * (1685501350538305436761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02AtanP3 * (q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P02AtanP3 * (q11EdgeS004G016082P02AtanDown ^ 2)) = q11EdgeS004G016082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02AtanDown ^ 2) 3 q11EdgeS004G016082P02AtanP3 q11EdgeS004G016082P02AtanP4 q11EdgeS004G016082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e7a08ed44b9076f : q11EdgeS004G016082P02AtanP5 = N3.frac (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanP5_exact : (q11EdgeS004G016082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P02AtanP5 = N3.frac (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e7a08ed44b9076f
  have hBridge2 : q11EdgeS004G016082P02AtanP4 = N3.frac (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e52df4c8c4274b9
  have hBridge3 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge10 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8070796916009363527205874530917111161162740671427174576332932063397130172904022396641 : Int) * (1685501350538305436761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02AtanP4 * (q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P02AtanP4 * (q11EdgeS004G016082P02AtanDown ^ 2)) = q11EdgeS004G016082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02AtanDown ^ 2) 4 q11EdgeS004G016082P02AtanP4 q11EdgeS004G016082P02AtanP5 q11EdgeS004G016082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0fa6a6a38a49ec92 : q11EdgeS004G016082P02AtanP6 = N3.frac (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanP6_exact : (q11EdgeS004G016082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P02AtanP6 = N3.frac (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0fa6a6a38a49ec92
  have hBridge2 : q11EdgeS004G016082P02AtanP5 = N3.frac (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e7a08ed44b9076f
  have hBridge3 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41054857819 : Int) * (-41054857819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685501350538305436761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P02AtanDown ^ 2) = (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanDown) := pow_two q11EdgeS004G016082P02AtanDown
  have hBridge10 : (q11EdgeS004G016082P02AtanDown ^ 2) = N3.frac (1685501350538305436761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13603339101854172696628015516469589395570168492888506152827218645831242620690196269087712189307559484319801 : Int) * (1685501350538305436761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P02AtanP5 * (q11EdgeS004G016082P02AtanDown ^ 2)) = N3.frac (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P02AtanP5 * (q11EdgeS004G016082P02AtanDown ^ 2)) = q11EdgeS004G016082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P02AtanDown ^ 2) 5 q11EdgeS004G016082P02AtanP5 q11EdgeS004G016082P02AtanP6 q11EdgeS004G016082P02AtanP5_exact hBridge19
def q11EdgeS004G016082P02AtanSeries : QI := ⟨((-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371 : Rat) / (45045 * 2 ^ 520)), ((-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G016082P02AtanShifted : QI := ⟨((6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G016082P02AtanPositive : QI := ⟨((3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401 : Rat) / (859165191650390625 * 2 ^ 520)), ((16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082P02AtanValue : QI := ⟨((1258358682901 : Rat) / 1099511627776), ((1258358682903 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8d4eea396b7743a3 : q11EdgeS004G016082P02AtanSeries.lo = N3.frac (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62c2bd70344da8b1 : q11EdgeS004G016082P02AtanSeries.hi = N3.frac (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanSeries_exact : atser q11EdgeS004G016082P02AtanRatio = q11EdgeS004G016082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P02AtanRatio q11EdgeS004G016082P02AtanDown q11EdgeS004G016082P02AtanUp q11EdgeS004G016082P02AtanH0 q11EdgeS004G016082P02AtanP6 q11EdgeS004G016082P02AtanSeries
    q11EdgeS004G016082P02AtanDown_exact q11EdgeS004G016082P02AtanUp_exact q11EdgeS004G016082P02AtanH0_exact q11EdgeS004G016082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P02AtanDown = N3.frac (-41054857819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082P02AtanUp = N3.frac (-20527428909) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082P02AtanH0 = N3.frac (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d0a000156c29b3f
  have hBridge7 : q11EdgeS004G016082P02AtanP6 = N3.frac (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0fa6a6a38a49ec92
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-41054857819 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41054857818 rfl
  have hBridge11 : q11EdgeS004G016082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-41054857819 : Int) * (8943341061163919220043226979178435225525636989145774662725979125740409238206570692996811087164105758978448966903417566478813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-367167595692909286231676058664115531614856226128787025042827751964834424377444862352556378203925177855139305021367244896974648190888847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanH0) = N3.frac (-367167595692909286231676058664115531614856226128787025042827751964834424377444862352556378203925177855139305021367244896974648190888847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082P02AtanDown) = N3.frac (41054857819) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-41054857819) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (41054857819 : Int) * (22928446428005746979931260499219105204721050322847776069260291771368223057463893774142296521391420669109797739597108408305604561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (941324108112334361975966546188891324708225608560859493703831975175978052718857625623531282359863067616720591499006872046515993952692912459 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082P02AtanDown) * q11EdgeS004G016082P02AtanP6) = N3.frac (941324108112334361975966546188891324708225608560859493703831975175978052718857625623531282359863067616720591499006872046515993952692912459) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (941324108112334361975966546188891324708225608560859493703831975175978052718857625623531282359863067616720591499006872046515993952692912459 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (941324108112334361975966546188891324708225608560859493703831975175978052718857625623531282359863067616720591499006872046515993952692912459 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082P02AtanDown) * q11EdgeS004G016082P02AtanP6) / (13 : Rat)) = N3.frac (941324108112334361975966546188891324708225608560859493703831975175978052718857625623531282359863067616720591499006872046515993952692912459) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-367167595692909286231676058664115531614856226128787025042827751964834424377444862352556378203925177855139305021367244896974648190888847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (941324108112334361975966546188891324708225608560859493703831975175978052718857625623531282359863067616720591499006872046515993952692912459 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanH0) - (((-q11EdgeS004G016082P02AtanDown) * q11EdgeS004G016082P02AtanP6) / (13 : Rat))) = N3.frac (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-367167595692909286231676058664115531614856226128787025042827751964834424377444862352556378203925177855139305021367244896974648190888847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (941324108112334361975966546188891324708225608560859493703831975175978052718857625623531282359863067616720591499006872046515993952692912459 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5770419025266780916447247775936491307259844127598006692953462781064100904428742313879133456576265304034305277736439766451317691157113990860894571691448563777501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanH0) + (((-q11EdgeS004G016082P02AtanDown) * q11EdgeS004G016082P02AtanP6) / (13 : Rat))) = N3.frac (-5770419025266780916447247775936491307259844127598006692953462781064100904428742313879133456576265304034305277736439766451317691157113990860894571691448563777501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20527428909 : Int) * 1099511627776 - (-41054857819 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G016082P02AtanUp - q11EdgeS004G016082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5770419025266780916447247775936491307259844127598006692953462781064100904428742313879133456576265304034305277736439766451317691157113990860894571691448563777501 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanH0) + (((-q11EdgeS004G016082P02AtanDown) * q11EdgeS004G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P02AtanUp - q11EdgeS004G016082P02AtanDown)) = N3.frac (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082P02AtanSeries.lo = N3.frac (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d4eea396b7743a3
  have hBridge53 : q11EdgeS004G016082P02AtanSeries.hi = N3.frac (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62c2bd70344da8b1
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanH0) - (((-q11EdgeS004G016082P02AtanDown) * q11EdgeS004G016082P02AtanP6) / (13 : Rat))) = q11EdgeS004G016082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082P02AtanDown * q11EdgeS004G016082P02AtanH0) + (((-q11EdgeS004G016082P02AtanDown) * q11EdgeS004G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P02AtanUp - q11EdgeS004G016082P02AtanDown)) = q11EdgeS004G016082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0253515186251549 : q11EdgeS004G016082P02AtanShifted.lo = N3.frac (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00dbb0b231ddbcfd : q11EdgeS004G016082P02AtanShifted.hi = N3.frac (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanShifted_exact : atanS q11EdgeS004G016082P02AtanReduced = q11EdgeS004G016082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P02AtanReduced q11EdgeS004G016082P02AtanRatio q11EdgeS004G016082P02AtanIndex q11EdgeS004G016082P02AtanSeries q11EdgeS004G016082P02AtanShifted
    q11EdgeS004G016082P02AtanIndex_exact q11EdgeS004G016082P02AtanRatio_exact q11EdgeS004G016082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P02AtanSeries.lo = N3.frac (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d4eea396b7743a3
  have hBridge9 : q11EdgeS004G016082P02AtanSeries.hi = N3.frac (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62c2bd70344da8b1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5770419025266780922970623845154968435753292292687023573181466248390857195796297901848661361917948649605377064490290825035191390245231614143250409783610447118371 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G016082P02AtanSeries.lo) = N3.frac (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5770419025126161752998263905873907260043810951355561089617119155573650179182417443903997114217946115621810281895545362338953929828788536796421030879826722799581 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G016082P02AtanSeries.hi) = N3.frac (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P02AtanShifted.lo = N3.frac (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0253515186251549
  have hBridge21 : q11EdgeS004G016082P02AtanShifted.hi = N3.frac (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00dbb0b231ddbcfd
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G016082P02AtanSeries.lo) = q11EdgeS004G016082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G016082P02AtanSeries.hi) = q11EdgeS004G016082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b0cb67c38788cc84 : q11EdgeS004G016082P02AtanPositive.lo = N3.frac (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_388db7400bbd1e50 : q11EdgeS004G016082P02AtanPositive.hi = N3.frac (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P02AtanPositive_exact : atanP q11EdgeS004G016082P02AtanMagnitude = q11EdgeS004G016082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P02AtanMagnitude q11EdgeS004G016082P02AtanReduced q11EdgeS004G016082P02AtanShifted q11EdgeS004G016082P02AtanPositive
    q11EdgeS004G016082P02AtanReduced_exact q11EdgeS004G016082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P02AtanMagnitude = N3.frac (8685771754398316) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (1 : Int) * 3944916357421875 < (8685771754398316 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4740855396976440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P02AtanShifted.lo = N3.frac (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0253515186251549
  have hBridge24 : q11EdgeS004G016082P02AtanShifted.hi = N3.frac (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00dbb0b231ddbcfd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1257233677181580118682485631909427144306074050601122417531583845571550250380864948010317667151009914744416876252927974662880656428430759469776075345715052969248467625589939031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P02AtanShifted.hi) = N3.frac (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6286168385894490104317982707373773673093713186462149986455879704793644824454433910850445963237647283147295607527538979062511801067843713485434097309772303265101944055208507213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P02AtanShifted.lo) = N3.frac (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P02AtanPositive.lo = N3.frac (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0cb67c38788cc84
  have hBridge46 : q11EdgeS004G016082P02AtanPositive.hi = N3.frac (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_388db7400bbd1e50
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P02AtanShifted.hi) = q11EdgeS004G016082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P02AtanShifted.lo) = q11EdgeS004G016082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P02AtanValue_exact : atanI q11EdgeS004G016082P02AtanArgument = q11EdgeS004G016082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P02AtanArgument q11EdgeS004G016082P02AtanMagnitude q11EdgeS004G016082P02AtanPositive q11EdgeS004G016082P02AtanValue
    q11EdgeS004G016082P02AtanMagnitude_exact q11EdgeS004G016082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P02AtanArgument = N3.frac (8685771754398316) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (0 : Int) * 3944916357421875 ≤ (8685771754398316 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8685771754398316 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P02AtanPositive.lo = N3.frac (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0cb67c38788cc84
  have hBridge10 : q11EdgeS004G016082P02AtanPositive.hi = N3.frac (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_388db7400bbd1e50
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1258358682901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2108252714299644459171775910502634847449757086839304633154296575643334773586743551050134196773140522712425306759231189295884936846585255779894192597827531194081172486331826176 rfl
  have hInt13 : (3375040918510519267312108093663652547079812512185262894045972619762973180456075382511403522388967555552918488946642644219165186663515659611644679050007935859448516320839263401 : Int) * 1099511627776 < ((1258358682901 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 840744884353989751523106687369349228782215732440892435691200617874472163594227755444203829403266532464808506971287678676318889575602894821849477907441307205918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P02AtanPositive.lo) = N3.frac (1258358682901) 1099511627776 := root129_rdn_cert (1258358682901 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1258358682903 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10541264352797495311637441811804103950670107214129462754410284050170567377791394476653408697309089698946625851313280697335362565320841652577620411748614279805000089241839992831 rfl
  have hInt17 : (16875204592566006825728710860457965639103091692416576173337701942360977256451405171596105157891764351001739669124724291727148259735151353620974770329397344643426567439569225907 : Int) * 1099511627776 ≤ (1258358682903 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4203723640470675741836971177555816430489756882271522589817201917418467308113462055818281433572945576939543217339313642525656566790099100431097940777729912194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G016082P02AtanPositive.hi) = N3.frac (1258358682903) 1099511627776 := root129_rup_cert (1258358682903 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P02AtanValue.lo = N3.frac (1258358682901) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P02AtanValue.hi = N3.frac (1258358682903) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1258358682901 : Int) * 1099511627776 = (1258358682901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P02AtanPositive.lo) = q11EdgeS004G016082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1258358682903 : Int) * 1099511627776 = (1258358682903 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P02AtanPositive.hi) = q11EdgeS004G016082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P02 : EV := ⟨⟨((80230787625 : Rat) / 549755813888), ((160461575259 : Rat) / 1099511627776)⟩, ⟨((156894260083 : Rat) / 274877906944), ((39223565021 : Rat) / 68719476736)⟩, ⟨((1258358682901 : Rat) / 1099511627776), ((1258358682903 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P02AtU_exact : edge q11EdgeS004G016082P02U q11EdgeS004G016082Y = q11EdgeS004G016082P02 := by
  refine q11Edge082_exact q11EdgeS004G016082P02U q11EdgeS004G016082Y q11EdgeS004G016082P02LogArgument q11EdgeS004G016082P02AtanArgument q11EdgeS004G016082P02LogValue q11EdgeS004G016082P02AtanValue q11EdgeS004G016082P02
    q11EdgeS004G016082P02LogArgument_exact q11EdgeS004G016082P02AtanArgument_exact q11EdgeS004G016082P02LogValue_exact q11EdgeS004G016082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P02U = N3.frac (4342885877199158) (2695360683038125) := rfl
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
  have hInt18 : (0 : Int) * 2695360683038125 ≤ (4342885877199158 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4342885877199158 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P02LogValue.lo = N3.frac (156894260083) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G016082P02LogValue.hi = N3.frac (39223565021) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (156894260083 : Int) * (274877906944 : Int) = (156894260083 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.lo) = N3.frac (156894260083) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39223565021 : Int) * (68719476736 : Int) = (39223565021 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.hi) = N3.frac (39223565021) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P02AtanValue.lo = N3.frac (1258358682901) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P02AtanValue.hi = N3.frac (1258358682903) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((156894260083 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-117983646861 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.lo) - (1 : Rat)) = N3.frac (-117983646861) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (370447551506335001477120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4342885877199158 : Int) * (-117983646861 : Int) * (370447551506335001477120000 : Int) = (-256194756846544834619271519 : Int) * 2695360683038125 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.lo) - (1 : Rat))) = N3.frac (-256194756846544834619271519) (370447551506335001477120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1258358682901 : Int) * (9483457318562176037814272 : Int) = (7942591602688001889609375 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.lo) = N3.frac (7942591602688001889609375) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370447551506335001477120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-256194756846544834619271519 : Int) * 9483457318562176037814272 + (7942591602688001889609375 : Int) * 370447551506335001477120000) * (5927160824101360023633920000 : Int) = (865003642135283827097515071 : Int) * 370447551506335001477120000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.lo)) = N3.frac (865003642135283827097515071) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39223565021 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-29495911715 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.hi) - (1 : Rat)) = N3.frac (-29495911715) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (18522377575316750073856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4342885877199158 : Int) * (-29495911715 : Int) * (18522377575316750073856000 : Int) = (-12809737842218669584033597 : Int) * 2695360683038125 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.hi) - (1 : Rat))) = N3.frac (-12809737842218669584033597) (18522377575316750073856000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1258358682903 : Int) * (9483457318562176037814272 : Int) = (7942591602700625621953125 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.hi) = N3.frac (7942591602700625621953125) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18522377575316750073856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1185432164820272004726784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12809737842218669584033597 : Int) * 9483457318562176037814272 + (7942591602700625621953125 : Int) * 18522377575316750073856000) * (1185432164820272004726784000 : Int) = (173000728435583349365990417 : Int) * 18522377575316750073856000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.hi)) = N3.frac (173000728435583349365990417) (1185432164820272004726784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (160461575250 : Int) * 5927160824101360023633920000 ≤ (865003642135283827097515071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942106076079700667422212096 rfl
  have hInt80 : (865003642135283827097515071 : Int) * 1099511627776 < ((160461575250 : Int)+1) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4985054748021659356211707903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.lo))) = N3.frac (160461575250) 1099511627776 := root129_rdn_cert (160461575250 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1185432164820272004726784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((160461575259 : Int)-1) * 1185432164820272004726784000 < (173000728435583349365990417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80042091024838425776750591 rfl
  have hInt84 : (173000728435583349365990417 : Int) * 1099511627776 ≤ (160461575259 : Int) * 1185432164820272004726784000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1105390073795433578950033408 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.hi))) = N3.frac (160461575259) 1099511627776 := root129_rup_cert (160461575259 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P02.g.lo = N3.frac (80230787625) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (160461575250 : Int) * 549755813888 = (80230787625 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.lo))) = q11EdgeS004G016082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P02.g.hi = N3.frac (160461575259) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160461575259 : Int) * 1099511627776 = (160461575259 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P02AtanValue.hi))) = q11EdgeS004G016082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P02.l.lo = N3.frac (156894260083) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (156894260083 : Int) * 274877906944 = (156894260083 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.lo) = q11EdgeS004G016082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P02.l.hi = N3.frac (39223565021) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39223565021 : Int) * 68719476736 = (39223565021 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P02LogValue.hi) = q11EdgeS004G016082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P02.a.lo = N3.frac (1258358682901) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1258358682901 : Int) * 1099511627776 = (1258358682901 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P02AtanValue.lo = q11EdgeS004G016082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P02.a.hi = N3.frac (1258358682903) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1258358682903 : Int) * 1099511627776 = (1258358682903 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P02AtanValue.hi = q11EdgeS004G016082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P02_exact : edge (q11EdgeS004G016082X - pinnedEdge 2) q11EdgeS004G016082Y = q11EdgeS004G016082P02 := by
  rw [q11EdgeS004G016082P02U_exact]
  exact q11EdgeS004G016082P02AtU_exact

end Li2Lean.P0.Q11Data
end
