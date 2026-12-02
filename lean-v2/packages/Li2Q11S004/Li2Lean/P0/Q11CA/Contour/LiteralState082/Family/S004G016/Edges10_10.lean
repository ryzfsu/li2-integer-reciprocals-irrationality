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
def q11EdgeS004G016082F01U : Rat := ((9733607243275408 : Rat) / 2695360683038125)
def q11EdgeS004G016082F01LogArgument : Rat := ((394534804932428625250341278781481 : Rat) / 29059876846670990964320814062500)
def q11EdgeS004G016082F01AtanArgument : Rat := ((19467214486550816 : Rat) / 3944916357421875)
theorem q11EdgeS004G016082F01U_exact : q11EdgeS004G016082X + frequencyEdge 1 = q11EdgeS004G016082F01U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 2 + (3 : Int) * 5390721366076250) * (2695360683038125 : Int) = (9733607243275408 : Int) * 5390721366076250 * 2 := rfl
  have hBridge7 : (q11EdgeS004G016082X + frequencyEdge 1) = N3.frac (9733607243275408) (2695360683038125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082F01U = N3.frac (9733607243275408) (2695360683038125) := rfl
  have hInt9 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9733607243275408 : Int) * 2695360683038125 = (9733607243275408 : Int) * 2695360683038125 := rfl
  have hBridge12 : (q11EdgeS004G016082X + frequencyEdge 1) = q11EdgeS004G016082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082F01LogArgument_exact : q11EdgeS004G016082F01U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082F01LogArgument := by
  have hBridge1 : q11EdgeS004G016082F01U = N3.frac (9733607243275408) (2695360683038125) := rfl
  have hInt2 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9733607243275408 : Int) * (9733607243275408 : Int) * (7264969211667747741080203515625 : Int) = (94743109966343487656236137566464 : Int) * 2695360683038125 * 2695360683038125 := rfl
  have hBridge6 : (q11EdgeS004G016082F01U * q11EdgeS004G016082F01U) = N3.frac (94743109966343487656236137566464) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01U ^ 2) = (q11EdgeS004G016082F01U * q11EdgeS004G016082F01U) := pow_two q11EdgeS004G016082F01U
  have hBridge8 : (q11EdgeS004G016082F01U ^ 2) = N3.frac (94743109966343487656236137566464) (7264969211667747741080203515625) := hBridge7.trans hBridge6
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
  have hInt20 : ((94743109966343487656236137566464 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 7264969211667747741080203515625) * (29059876846670990964320814062500 : Int) = (394534804932428625250341278781481 : Int) * 7264969211667747741080203515625 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082F01U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (394534804932428625250341278781481) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082F01LogArgument = N3.frac (394534804932428625250341278781481) (29059876846670990964320814062500) := rfl
  have hInt23 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (394534804932428625250341278781481 : Int) * 29059876846670990964320814062500 = (394534804932428625250341278781481 : Int) * 29059876846670990964320814062500 := rfl
  have hBridge26 : ((q11EdgeS004G016082F01U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082F01AtanArgument_exact : q11EdgeS004G016082F01U / q11EdgeS004G016082Y = q11EdgeS004G016082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G016082F01U = N3.frac (9733607243275408) (2695360683038125) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9733607243275408 : Int) * 8625154185722 * (3944916357421875 : Int) = (19467214486550816 : Int) * 2695360683038125 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082F01U / q11EdgeS004G016082Y) = N3.frac (19467214486550816) (3944916357421875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082F01AtanArgument = N3.frac (19467214486550816) (3944916357421875) := rfl
  have hInt10 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19467214486550816 : Int) * 3944916357421875 = (19467214486550816 : Int) * 3944916357421875 := rfl
  have hBridge13 : (q11EdgeS004G016082F01U / q11EdgeS004G016082Y) = q11EdgeS004G016082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082F01LogK : Int := 4
def q11EdgeS004G016082F01LogDown : Rat := ((932977985149 : Rat) / 1099511627776)
def q11EdgeS004G016082F01LogUp : Rat := ((466488992575 : Rat) / 549755813888)
def q11EdgeS004G016082F01LogY : Rat := ((-166533642627 : Rat) / 2032489612925)
theorem q11EdgeS004G016082F01LogK_exact : logRed q11EdgeS004G016082F01LogArgument = q11EdgeS004G016082F01LogK := by
  have hBridge1 : q11EdgeS004G016082F01LogArgument = N3.frac (394534804932428625250341278781481) (29059876846670990964320814062500) := rfl
  have hInt2 : (29059876846670990964320814062500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11418010883740168953997296535579 : Int) * 394534804932428625250341278781481 + (155017955530284042179769879307085 : Int) * 29059876846670990964320814062500 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082F01LogArgument.num = (394534804932428625250341278781481 : Int) ∧ q11EdgeS004G016082F01LogArgument.den = (29059876846670990964320814062500 : Nat) := N3.canonical hInt2 (-11418010883740168953997296535579) (155017955530284042179769879307085) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 394534804932428625250341278781481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (394534804932428625250341278781481 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 394534804932428625250341278781481 = 108 := N3.log2 hInt5 hInt6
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
  have hInt21 : (394534804932428625250341278781481 : Int) * 1 * (464958029546735855429133025000000 : Int) = (394534804932428625250341278781481 : Int) * 29059876846670990964320814062500 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082F01LogArgument / pow2z (4 : Int)) = N3.frac (394534804932428625250341278781481) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (394534804932428625250341278781481 : Int) * 3 ≤ (4 : Int) * 464958029546735855429133025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676227703389657545965508263655557 rfl
  have hBridge42 : (q11EdgeS004G016082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt45 : (2 : Int) * 464958029546735855429133025000000 ≤ (394534804932428625250341278781481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253688355703814164892757786344443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 104 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G016082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 394534804932428625250341278781481 : Int) - (Nat.log2 29059876846670990964320814062500 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G016082F01LogDown_exact : rdn (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK) = q11EdgeS004G016082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogArgument = N3.frac (394534804932428625250341278781481) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394534804932428625250341278781481 : Int) * 1 * (464958029546735855429133025000000 : Int) = (394534804932428625250341278781481 : Int) * 29059876846670990964320814062500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK) = N3.frac (394534804932428625250341278781481) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (464958029546735855429133025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (932977985149 : Int) * 464958029546735855429133025000000 ≤ (394534804932428625250341278781481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178403309953152512156138389016256 rfl
  have hInt18 : (394534804932428625250341278781481 : Int) * 1099511627776 < ((932977985149 : Int)+1) * 464958029546735855429133025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286554719593583343272994635983743 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK)) = N3.frac (932977985149) 1099511627776 := root129_rdn_cert (932977985149 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F01LogDown = N3.frac (932977985149) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (932977985149 : Int) * 1099511627776 = (932977985149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK)) = q11EdgeS004G016082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F01LogUp_exact : rup (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK) = q11EdgeS004G016082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogArgument = N3.frac (394534804932428625250341278781481) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394534804932428625250341278781481 : Int) * 1 * (464958029546735855429133025000000 : Int) = (394534804932428625250341278781481 : Int) * 29059876846670990964320814062500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK) = N3.frac (394534804932428625250341278781481) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (464958029546735855429133025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((932977985150 : Int)-1) * 464958029546735855429133025000000 < (394534804932428625250341278781481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178403309953152512156138389016255 rfl
  have hInt18 : (394534804932428625250341278781481 : Int) * 1099511627776 ≤ (932977985150 : Int) * 464958029546735855429133025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286554719593583343272994635983744 rfl
  have hBridge19 : (rup (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK)) = N3.frac (932977985150) 1099511627776 := root129_rup_cert (932977985150 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F01LogUp = N3.frac (466488992575) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (932977985150 : Int) * 549755813888 = (466488992575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082F01LogArgument / pow2z q11EdgeS004G016082F01LogK)) = q11EdgeS004G016082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F01LogY_exact : logCoordinate q11EdgeS004G016082F01LogDown = q11EdgeS004G016082F01LogY := by
  have hBridge1 : q11EdgeS004G016082F01LogDown = N3.frac (932977985149) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((932977985149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-166533642627 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082F01LogDown - (1 : Rat)) = N3.frac (-166533642627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((932977985149 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2032489612925 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082F01LogDown + (1 : Rat)) = N3.frac (2032489612925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-166533642627 : Int) * 1099511627776 * (2032489612925 : Int) = (-166533642627 : Int) * 1099511627776 * (2032489612925 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082F01LogDown - (1 : Rat)) / (q11EdgeS004G016082F01LogDown + (1 : Rat))) = N3.frac (-166533642627) (2032489612925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082F01LogDown = ((q11EdgeS004G016082F01LogDown - (1 : Rat)) / (q11EdgeS004G016082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082F01LogDown = N3.frac (-166533642627) (2032489612925) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt23 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-166533642627 : Int) * 2032489612925 = (-166533642627 : Int) * 2032489612925 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082F01LogDown = q11EdgeS004G016082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082F01LogH0 : Rat := ((8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788 : Rat) / 8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375)
def q11EdgeS004G016082F01LogH1 : Rat := ((2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591 : Rat) / 6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125)
def q11EdgeS004G016082F01LogH2 : Rat := ((99171421389875129122025887685756583528999442743750709117722617895280100768 : Rat) / 493478287361208473687526121223423693466804683029616048305193043452880859375)
def q11EdgeS004G016082F01LogH3 : Rat := ((17154874234609567358095298984485469656929091719317 : Rat) / 119456938218538604240952538321662139217672908984375)
def q11EdgeS004G016082F01LogH4 : Rat := ((4153705034569794160069276 : Rat) / 37179126239832146943500625)
def q11EdgeS004G016082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F01LogP1 : Rat := ((27733454126617351461129 : Rat) / 4131014026648016327055625)
def q11EdgeS004G016082F01LogP2 : Rat := ((769144477793189000730061510163066111197954641 : Rat) / 17065276888362657748707505474523162745381844140625)
def q11EdgeS004G016082F01LogP3 : Rat := ((21331033091618465334179868324350831695426903088000980052177616649689 : Rat) / 70496898194458353383932303031917670495257811861373721186456149064697265625)
def q11EdgeS004G016082F01LogP4 : Rat := ((591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881 : Rat) / 291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625)
def q11EdgeS004G016082F01LogP5 : Rat := ((16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649 : Rat) / 1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625)
def q11EdgeS004G016082F01LogP6 : Rat := ((455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721 : Rat) / 4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625)
theorem q11EdgeS004G016082F01LogH6_exact : hsum (q11EdgeS004G016082F01LogY ^ 2) 6 0 = q11EdgeS004G016082F01LogH6 := by
  have hBridge1 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt2 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge6 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge8 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082F01LogH5_exact : hsum (q11EdgeS004G016082F01LogY ^ 2) 5 1 = q11EdgeS004G016082F01LogH5 := by
  have hBridge1 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt2 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge6 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge8 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27733454126617351461129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4131014026648016327055625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH6)) = q11EdgeS004G016082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 5 0 q11EdgeS004G016082F01LogH6 q11EdgeS004G016082F01LogH5 q11EdgeS004G016082F01LogH6_exact hBridge32
theorem q11EdgeS004G016082F01LogH4_exact : hsum (q11EdgeS004G016082F01LogY ^ 2) 4 2 = q11EdgeS004G016082F01LogH4 := by
  have hBridge1 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt2 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge6 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge8 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogH4 = N3.frac (4153705034569794160069276) (37179126239832146943500625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27733454126617351461129 : Int) * (1 : Int) * (4131014026648016327055625 : Int) = (2521223102419759223739 : Int) * 4131014026648016327055625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH5) = N3.frac (2521223102419759223739) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37179126239832146943500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4131014026648016327055625 + (2521223102419759223739 : Int) * 9) * (37179126239832146943500625 : Int) = (4153705034569794160069276 : Int) * 9 * 4131014026648016327055625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH5)) = N3.frac (4153705034569794160069276) (37179126239832146943500625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37179126239832146943500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37179126239832146943500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4153705034569794160069276 : Int) * 37179126239832146943500625 = (4153705034569794160069276 : Int) * 37179126239832146943500625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH5)) = q11EdgeS004G016082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 4 1 q11EdgeS004G016082F01LogH5 q11EdgeS004G016082F01LogH4 q11EdgeS004G016082F01LogH5_exact hBridge32
theorem q11EdgeS004G016082F01LogH3_exact : hsum (q11EdgeS004G016082F01LogY ^ 2) 3 3 = q11EdgeS004G016082F01LogH3 := by
  have hBridge1 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt2 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge6 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge8 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogH3 = N3.frac (17154874234609567358095298984485469656929091719317) (119456938218538604240952538321662139217672908984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F01LogH4 = N3.frac (4153705034569794160069276) (37179126239832146943500625) := rfl
  have hInt19 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37179126239832146943500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17065276888362657748707505474523162745381844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27733454126617351461129 : Int) * (4153705034569794160069276 : Int) * (17065276888362657748707505474523162745381844140625 : Int) = (12799620892415658483970501423186701649606796956 : Int) * 4131014026648016327055625 * 37179126239832146943500625 := rfl
  have hBridge23 : ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH4) = N3.frac (12799620892415658483970501423186701649606796956) (17065276888362657748707505474523162745381844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17065276888362657748707505474523162745381844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119456938218538604240952538321662139217672908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17065276888362657748707505474523162745381844140625 + (12799620892415658483970501423186701649606796956 : Int) * 7) * (119456938218538604240952538321662139217672908984375 : Int) = (17154874234609567358095298984485469656929091719317 : Int) * 7 * 17065276888362657748707505474523162745381844140625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH4)) = N3.frac (17154874234609567358095298984485469656929091719317) (119456938218538604240952538321662139217672908984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119456938218538604240952538321662139217672908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119456938218538604240952538321662139217672908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17154874234609567358095298984485469656929091719317 : Int) * 119456938218538604240952538321662139217672908984375 = (17154874234609567358095298984485469656929091719317 : Int) * 119456938218538604240952538321662139217672908984375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH4)) = q11EdgeS004G016082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 3 2 q11EdgeS004G016082F01LogH4 q11EdgeS004G016082F01LogH3 q11EdgeS004G016082F01LogH4_exact hBridge32
theorem q11EdgeS004G016082F01LogH2_exact : hsum (q11EdgeS004G016082F01LogY ^ 2) 2 4 = q11EdgeS004G016082F01LogH2 := by
  have hBridge1 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt2 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge6 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge8 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogH2 = N3.frac (99171421389875129122025887685756583528999442743750709117722617895280100768) (493478287361208473687526121223423693466804683029616048305193043452880859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F01LogH3 = N3.frac (17154874234609567358095298984485469656929091719317) (119456938218538604240952538321662139217672908984375) := rfl
  have hInt19 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119456938218538604240952538321662139217672908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27733454126617351461129 : Int) * (17154874234609567358095298984485469656929091719317 : Int) * (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) = (475763917633434384520663441071844835638506137827499456684009204703928893 : Int) * 4131014026648016327055625 * 119456938218538604240952538321662139217672908984375 := rfl
  have hBridge23 : ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH3) = N3.frac (475763917633434384520663441071844835638506137827499456684009204703928893) (493478287361208473687526121223423693466804683029616048305193043452880859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 493478287361208473687526121223423693466804683029616048305193043452880859375 + (475763917633434384520663441071844835638506137827499456684009204703928893 : Int) * 5) * (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) = (99171421389875129122025887685756583528999442743750709117722617895280100768 : Int) * 5 * 493478287361208473687526121223423693466804683029616048305193043452880859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH3)) = N3.frac (99171421389875129122025887685756583528999442743750709117722617895280100768) (493478287361208473687526121223423693466804683029616048305193043452880859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99171421389875129122025887685756583528999442743750709117722617895280100768 : Int) * 493478287361208473687526121223423693466804683029616048305193043452880859375 = (99171421389875129122025887685756583528999442743750709117722617895280100768 : Int) * 493478287361208473687526121223423693466804683029616048305193043452880859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH3)) = q11EdgeS004G016082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 2 3 q11EdgeS004G016082F01LogH3 q11EdgeS004G016082F01LogH2 q11EdgeS004G016082F01LogH3_exact hBridge32
theorem q11EdgeS004G016082F01LogH1_exact : hsum (q11EdgeS004G016082F01LogY ^ 2) 1 5 = q11EdgeS004G016082F01LogH1 := by
  have hBridge1 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt2 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge6 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge8 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogH1 = N3.frac (2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591) (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F01LogH2 = N3.frac (99171421389875129122025887685756583528999442743750709117722617895280100768) (493478287361208473687526121223423693466804683029616048305193043452880859375) := rfl
  have hInt19 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493478287361208473687526121223423693466804683029616048305193043452880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2038565726935392720370732915150073601592723119696013679015788025477986463916322208852857513427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27733454126617351461129 : Int) * (99171421389875129122025887685756583528999442743750709117722617895280100768 : Int) * (2038565726935392720370732915150073601592723119696013679015788025477986463916322208852857513427734375 : Int) = (2750366065787540676271310787247698733603358311256832805617611433998933267196567501689843155047072 : Int) * 4131014026648016327055625 * 493478287361208473687526121223423693466804683029616048305193043452880859375 := rfl
  have hBridge23 : ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH2) = N3.frac (2750366065787540676271310787247698733603358311256832805617611433998933267196567501689843155047072) (2038565726935392720370732915150073601592723119696013679015788025477986463916322208852857513427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2038565726935392720370732915150073601592723119696013679015788025477986463916322208852857513427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2038565726935392720370732915150073601592723119696013679015788025477986463916322208852857513427734375 + (2750366065787540676271310787247698733603358311256832805617611433998933267196567501689843155047072 : Int) * 3) * (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 : Int) = (2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591 : Int) * 3 * 2038565726935392720370732915150073601592723119696013679015788025477986463916322208852857513427734375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH2)) = N3.frac (2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591) (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591 : Int) * 6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 = (2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591 : Int) * 6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH2)) = q11EdgeS004G016082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 1 4 q11EdgeS004G016082F01LogH2 q11EdgeS004G016082F01LogH1 q11EdgeS004G016082F01LogH2_exact hBridge32
theorem q11EdgeS004G016082F01LogH0_exact : hsum (q11EdgeS004G016082F01LogY ^ 2) 0 6 = q11EdgeS004G016082F01LogH0 := by
  have hBridge1 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt2 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge6 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge8 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F01LogH0 = N3.frac (8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788) (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F01LogH1 = N3.frac (2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591) (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125) := rfl
  have hInt19 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27733454126617351461129 : Int) * (2046816825132755342399546847511816697793533194629784177432640859779983263717911911357927042892875591 : Int) * (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) = (18921766841802613168692794219561642187465554689733135528726950045967110173376916558492489020630042975216712489042756467413 : Int) * 4131014026648016327055625 * 6115697180806178161112198745450220804778169359088041037047364076433959391748966626558572540283203125 := rfl
  have hBridge23 : ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH1) = N3.frac (18921766841802613168692794219561642187465554689733135528726950045967110173376916558492489020630042975216712489042756467413) (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 + (18921766841802613168692794219561642187465554689733135528726950045967110173376916558492489020630042975216712489042756467413 : Int) * 1) * (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) = (8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788 : Int) * 1 * 8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH1)) = N3.frac (8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788) (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788 : Int) * 8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 = (8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788 : Int) * 8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F01LogY ^ 2) * q11EdgeS004G016082F01LogH1)) = q11EdgeS004G016082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 0 5 q11EdgeS004G016082F01LogH1 q11EdgeS004G016082F01LogH0 q11EdgeS004G016082F01LogH1_exact hBridge32
theorem q11EdgeS004G016082F01LogP0_exact : (q11EdgeS004G016082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F01LogP0 := by
  have hBridge1 : q11EdgeS004G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082F01LogP1_exact : (q11EdgeS004G016082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F01LogP1 := by
  have hBridge1 : q11EdgeS004G016082F01LogP1 = N3.frac (27733454126617351461129) (4131014026648016327055625) := rfl
  have hBridge2 : q11EdgeS004G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt4 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge8 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge10 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27733454126617351461129 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 1 * 4131014026648016327055625 := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogP0 * (q11EdgeS004G016082F01LogY ^ 2)) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27733454126617351461129 : Int) * 4131014026648016327055625 = (27733454126617351461129 : Int) * 4131014026648016327055625 := rfl
  have hBridge19 : (q11EdgeS004G016082F01LogP0 * (q11EdgeS004G016082F01LogY ^ 2)) = q11EdgeS004G016082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 0 q11EdgeS004G016082F01LogP0 q11EdgeS004G016082F01LogP1 q11EdgeS004G016082F01LogP0_exact hBridge19
theorem q11EdgeS004G016082F01LogP2_exact : (q11EdgeS004G016082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F01LogP2 := by
  have hBridge1 : q11EdgeS004G016082F01LogP2 = N3.frac (769144477793189000730061510163066111197954641) (17065276888362657748707505474523162745381844140625) := rfl
  have hBridge2 : q11EdgeS004G016082F01LogP1 = N3.frac (27733454126617351461129) (4131014026648016327055625) := rfl
  have hBridge3 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt4 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge8 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge10 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge9.trans hBridge8
  have hInt11 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17065276888362657748707505474523162745381844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27733454126617351461129 : Int) * (27733454126617351461129 : Int) * (17065276888362657748707505474523162745381844140625 : Int) = (769144477793189000730061510163066111197954641 : Int) * 4131014026648016327055625 * 4131014026648016327055625 := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogP1 * (q11EdgeS004G016082F01LogY ^ 2)) = N3.frac (769144477793189000730061510163066111197954641) (17065276888362657748707505474523162745381844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17065276888362657748707505474523162745381844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17065276888362657748707505474523162745381844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (769144477793189000730061510163066111197954641 : Int) * 17065276888362657748707505474523162745381844140625 = (769144477793189000730061510163066111197954641 : Int) * 17065276888362657748707505474523162745381844140625 := rfl
  have hBridge19 : (q11EdgeS004G016082F01LogP1 * (q11EdgeS004G016082F01LogY ^ 2)) = q11EdgeS004G016082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 1 q11EdgeS004G016082F01LogP1 q11EdgeS004G016082F01LogP2 q11EdgeS004G016082F01LogP1_exact hBridge19
theorem q11EdgeS004G016082F01LogP3_exact : (q11EdgeS004G016082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F01LogP3 := by
  have hBridge1 : q11EdgeS004G016082F01LogP3 = N3.frac (21331033091618465334179868324350831695426903088000980052177616649689) (70496898194458353383932303031917670495257811861373721186456149064697265625) := rfl
  have hBridge2 : q11EdgeS004G016082F01LogP2 = N3.frac (769144477793189000730061510163066111197954641) (17065276888362657748707505474523162745381844140625) := rfl
  have hBridge3 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt4 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge8 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge10 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge9.trans hBridge8
  have hInt11 : (17065276888362657748707505474523162745381844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70496898194458353383932303031917670495257811861373721186456149064697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (769144477793189000730061510163066111197954641 : Int) * (27733454126617351461129 : Int) * (70496898194458353383932303031917670495257811861373721186456149064697265625 : Int) = (21331033091618465334179868324350831695426903088000980052177616649689 : Int) * 17065276888362657748707505474523162745381844140625 * 4131014026648016327055625 := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogP2 * (q11EdgeS004G016082F01LogY ^ 2)) = N3.frac (21331033091618465334179868324350831695426903088000980052177616649689) (70496898194458353383932303031917670495257811861373721186456149064697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70496898194458353383932303031917670495257811861373721186456149064697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70496898194458353383932303031917670495257811861373721186456149064697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21331033091618465334179868324350831695426903088000980052177616649689 : Int) * 70496898194458353383932303031917670495257811861373721186456149064697265625 = (21331033091618465334179868324350831695426903088000980052177616649689 : Int) * 70496898194458353383932303031917670495257811861373721186456149064697265625 := rfl
  have hBridge19 : (q11EdgeS004G016082F01LogP2 * (q11EdgeS004G016082F01LogY ^ 2)) = q11EdgeS004G016082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 2 q11EdgeS004G016082F01LogP2 q11EdgeS004G016082F01LogP3 q11EdgeS004G016082F01LogP2_exact hBridge19
theorem q11EdgeS004G016082F01LogP4_exact : (q11EdgeS004G016082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F01LogP4 := by
  have hBridge1 : q11EdgeS004G016082F01LogP4 = N3.frac (591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881) (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625) := rfl
  have hBridge2 : q11EdgeS004G016082F01LogP3 = N3.frac (21331033091618465334179868324350831695426903088000980052177616649689) (70496898194458353383932303031917670495257811861373721186456149064697265625) := rfl
  have hBridge3 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt4 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge8 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge10 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge9.trans hBridge8
  have hInt11 : (70496898194458353383932303031917670495257811861373721186456149064697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21331033091618465334179868324350831695426903088000980052177616649689 : Int) * (27733454126617351461129 : Int) * (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 : Int) = (591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881 : Int) * 70496898194458353383932303031917670495257811861373721186456149064697265625 * 4131014026648016327055625 := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogP3 * (q11EdgeS004G016082F01LogY ^ 2)) = N3.frac (591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881) (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881 : Int) * 291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 = (591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881 : Int) * 291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 := rfl
  have hBridge19 : (q11EdgeS004G016082F01LogP3 * (q11EdgeS004G016082F01LogY ^ 2)) = q11EdgeS004G016082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 3 q11EdgeS004G016082F01LogP3 q11EdgeS004G016082F01LogP4 q11EdgeS004G016082F01LogP3_exact hBridge19
theorem q11EdgeS004G016082F01LogP5_exact : (q11EdgeS004G016082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F01LogP5 := by
  have hBridge1 : q11EdgeS004G016082F01LogP5 = N3.frac (16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649) (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625) := rfl
  have hBridge2 : q11EdgeS004G016082F01LogP4 = N3.frac (591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881) (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625) := rfl
  have hBridge3 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt4 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge8 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge10 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge9.trans hBridge8
  have hInt11 : (291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (591583227719757407886500347703556856530003631614901084248901904861159527963728341893438881 : Int) * (27733454126617351461129 : Int) * (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 : Int) = (16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649 : Int) * 291223675276484674338676130735724800227531874242287668430826860782569494845188886978979644775390625 * 4131014026648016327055625 := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogP4 * (q11EdgeS004G016082F01LogY ^ 2)) = N3.frac (16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649) (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649 : Int) * 1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 = (16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649 : Int) * 1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 := rfl
  have hBridge19 : (q11EdgeS004G016082F01LogP4 * (q11EdgeS004G016082F01LogY ^ 2)) = q11EdgeS004G016082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 4 q11EdgeS004G016082F01LogP4 q11EdgeS004G016082F01LogP5 q11EdgeS004G016082F01LogP4_exact hBridge19
theorem q11EdgeS004G016082F01LogP6_exact : (q11EdgeS004G016082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F01LogP6 := by
  have hBridge1 : q11EdgeS004G016082F01LogP6 = N3.frac (455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721) (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625) := rfl
  have hBridge2 : q11EdgeS004G016082F01LogP5 = N3.frac (16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649) (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625) := rfl
  have hBridge3 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hInt4 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge8 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge10 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge9.trans hBridge8
  have hInt11 : (1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16406646308042118425481130178419796145056776625134386484849717586550850086429702344297298812580615961603808756649 : Int) * (27733454126617351461129 : Int) * (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 : Int) = (455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721 : Int) * 1203049087459145314071420995414683369308007216355387142049152796149009446978935764532348844047736438957225365543365478515625 * 4131014026648016327055625 := rfl
  have hBridge15 : (q11EdgeS004G016082F01LogP5 * (q11EdgeS004G016082F01LogY ^ 2)) = N3.frac (455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721) (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721 : Int) * 4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 = (455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721 : Int) * 4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 := rfl
  have hBridge19 : (q11EdgeS004G016082F01LogP5 * (q11EdgeS004G016082F01LogY ^ 2)) = q11EdgeS004G016082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01LogY ^ 2) 5 q11EdgeS004G016082F01LogP5 q11EdgeS004G016082F01LogP6 q11EdgeS004G016082F01LogP5_exact hBridge19
def q11EdgeS004G016082F01LogPositive : QI := ⟨((2867909990575 : Rat) / 1099511627776), ((2867909990577 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082F01LogPositive_exact : logPos q11EdgeS004G016082F01LogArgument q11EdgeS004G016082F01LogK = q11EdgeS004G016082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082F01LogArgument q11EdgeS004G016082F01LogK q11EdgeS004G016082F01LogDown q11EdgeS004G016082F01LogUp q11EdgeS004G016082F01LogY q11EdgeS004G016082F01LogH0 q11EdgeS004G016082F01LogP6 q11EdgeS004G016082F01LogPositive
    q11EdgeS004G016082F01LogDown_exact q11EdgeS004G016082F01LogUp_exact q11EdgeS004G016082F01LogY_exact q11EdgeS004G016082F01LogH0_exact q11EdgeS004G016082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F01LogDown = N3.frac (932977985149) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082F01LogUp = N3.frac (466488992575) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082F01LogY = N3.frac (-166533642627) (2032489612925) := rfl
  have hBridge7 : q11EdgeS004G016082F01LogH0 = N3.frac (8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788) (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375) := rfl
  have hBridge8 : q11EdgeS004G016082F01LogP6 = N3.frac (455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721) (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (932977985149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 932977985148 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2032489612925 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2032489612924 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-166533642627 : Int) * 1 < (0 : Int) * 2032489612925 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166533642626 rfl
  have hBridge16 : q11EdgeS004G016082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082F01LogY) = N3.frac (166533642627) (2032489612925) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-166533642627) (2032489612925))
  have hInt18 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-166533642627 : Int) * (8440265379055819811668639762122345227343516069177443129872796523089033239025927268284934397354785115675794271292601106076788 : Int) * (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 : Int) = (-1405588138312722587200931698688484931141544173630028124039852644145197215530868041283857616137221398582331578769815917948656730812042076 : Int) * 2032489612925 * 8421343612214017198499946967902783585156050514487709994344069573043066128852550351726441908334155072700577558803558349609375 := rfl
  have hBridge22 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0) = N3.frac (-1405588138312722587200931698688484931141544173630028124039852644145197215530868041283857616137221398582331578769815917948656730812042076) (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1405588138312722587200931698688484931141544173630028124039852644145197215530868041283857616137221398582331578769815917948656730812042076 : Int) * (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 : Int) = (-2811176276625445174401863397376969862283088347260056248079705288290394431061736082567715232274442797164663157539631835897313461624084152 : Int) * 1 * 17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) = N3.frac (-2811176276625445174401863397376969862283088347260056248079705288290394431061736082567715232274442797164663157539631835897313461624084152) (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10101092599551661369826370175013761615255138814136547491934350679933197205379650067494132926997328508993464637970705570046137845473441231793816387653350830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166533642627 : Int) * (455012972755722023299436788515082840179669473813082728842923723693066398812341459909718207001615278490677167530401069681902744943796721 : Int) * (10101092599551661369826370175013761615255138814136547491934350679933197205379650067494132926997328508993464637970705570046137845473441231793816387653350830078125 : Int) = (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067 : Int) * 2032489612925 * 4969812655039825445324112012282677292174845476590222014914974786172164469675231940641546256475478715388212683389896133899888252720892429351806640625 := rfl
  have hBridge32 : ((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) = N3.frac (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067) (10101092599551661369826370175013761615255138814136547491934350679933197205379650067494132926997328508993464637970705570046137845473441231793816387653350830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2032489612925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-166533642627 : Int) * (-166533642627 : Int) * (4131014026648016327055625 : Int) = (27733454126617351461129 : Int) * 2032489612925 * 2032489612925 := rfl
  have hBridge37 : (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) = N3.frac (27733454126617351461129) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082F01LogY ^ 2) = (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogY) := pow_two q11EdgeS004G016082F01LogY
  have hBridge39 : (q11EdgeS004G016082F01LogY ^ 2) = N3.frac (27733454126617351461129) (4131014026648016327055625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4131014026648016327055625 - (27733454126617351461129 : Int) * 1) * (4131014026648016327055625 : Int) = (4103280572521398975594496 : Int) * 1 * 4131014026648016327055625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2)) = N3.frac (4103280572521398975594496) (4131014026648016327055625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10101092599551661369826370175013761615255138814136547491934350679933197205379650067494132926997328508993464637970705570046137845473441231793816387653350830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4131014026648016327055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10033279179788066548799681058863437251166974357512745797017301360642415991670382597671796451322064143520995081439168738827981391887775825920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4103280572521398975594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067 : Int) * 4131014026648016327055625 * (10033279179788066548799681058863437251166974357512745797017301360642415991670382597671796451322064143520995081439168738827981391887775825920000000000000000000000 : Int) = (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067 : Int) * 10101092599551661369826370175013761615255138814136547491934350679933197205379650067494132926997328508993464637970705570046137845473441231793816387653350830078125 * (4103280572521398975594496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))) = N3.frac (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067) (10033279179788066548799681058863437251166974357512745797017301360642415991670382597671796451322064143520995081439168738827981391887775825920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10033279179788066548799681058863437251166974357512745797017301360642415991670382597671796451322064143520995081439168738827981391887775825920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067 : Int) * (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) = (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067 : Int) * 1 * 10033279179788066548799681058863437251166974357512745797017301360642415991670382597671796451322064143520995081439168738827981391887775825920000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2)))) = N3.frac (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067) (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G016082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G016082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((466488992575 : Int) * 1099511627776 - (932977985149 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G016082F01LogUp - q11EdgeS004G016082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (932977985149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (932977985149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (932977985149 : Int) = (1 : Int) * 1099511627776 * (932977985149 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082F01LogUp - q11EdgeS004G016082F01LogDown) / q11EdgeS004G016082F01LogDown) = N3.frac (1) (932977985149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2811176276625445174401863397376969862283088347260056248079705288290394431061736082567715232274442797164663157539631835897313461624084152 : Int) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 - (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067 : Int) * 17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875) * (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 : Int) = (-164786357168732745505307316111979281269271102856156738156758183713853220081890987584749197407127032178671771400465154101913313908194712335442075541270191571319 : Int) * 17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) = N3.frac (-164786357168732745505307316111979281269271102856156738156758183713853220081890987584749197407127032178671771400465154101913313908194712335442075541270191571319) (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-164786357168732745505307316111979281269271102856156738156758183713853220081890987584749197407127032178671771400465154101913313908194712335442075541270191571319 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000) * (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 : Int) = (2617029312927626830793254366688992829214545515941894047526671445554775867558301778594283424231273896065515747422100781728071590094123044715253074132612659904137 : Int) * 1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) + ((q11EdgeS004G016082F01LogK : Rat) * L2.lo)) = N3.frac (2617029312927626830793254366688992829214545515941894047526671445554775867558301778594283424231273896065515747422100781728071590094123044715253074132612659904137) (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2811176276625445174401863397376969862283088347260056248079705288290394431061736082567715232274442797164663157539631835897313461624084152 : Int) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 + (75774967795550298797501773548947383705781232622969054162313404619321212297596329921700459569082207999909511368736419896384516295840574335548426067 : Int) * 17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875) * (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) = (-823931785843512177590945479962301402799257619513372128318544980460941473600216295499150794375791759974220692586325951486829096701180792644618696557679861004461 : Int) * 17116293418697289118038450103425756008023864885912872791074031905783571490586698238779548519757585175270122116916585736110210418701171875 * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) = N3.frac (-823931785843512177590945479962301402799257619513372128318544980460941473600216295499150794375791759974220692586325951486829096701180792644618696557679861004461) (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932977985149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-823931785843512177590945479962301402799257619513372128318544980460941473600216295499150794375791759974220692586325951486829096701180792644618696557679861004461 : Int) * 932977985149 + (1 : Int) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000) * (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) = (-823931785838135159408578767884709132034293674215559062204897908662591122404773022882472552306713527482627254365473317707037881224402849604618696557679861004461 : Int) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 * 932977985149 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) + ((q11EdgeS004G016082F01LogUp - q11EdgeS004G016082F01LogDown) / q11EdgeS004G016082F01LogDown)) = N3.frac (-823931785838135159408578767884709132034293674215559062204897908662591122404773022882472552306713527482627254365473317707037881224402849604618696557679861004461) (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-823931785838135159408578767884709132034293674215559062204897908662591122404773022882472552306713527482627254365473317707037881224402849604618696557679861004461 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000) * (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Int) = (13085146564643662722104296204479727553482388781892421740714584186395579807390225410733975387868631878933653932650000489729928628950064273126513014595509948024659 : Int) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) + ((q11EdgeS004G016082F01LogUp - q11EdgeS004G016082F01LogDown) / q11EdgeS004G016082F01LogDown)) + ((q11EdgeS004G016082F01LogK : Rat) * L2.hi)) = N3.frac (13085146564643662722104296204479727553482388781892421740714584186395579807390225410733975387868631878933653932650000489729928628950064273126513014595509948024659) (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2867909990575 : Int) * 1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 ≤ (2617029312927626830793254366688992829214545515941894047526671445554775867558301778594283424231273896065515747422100781728071590094123044715253074132612659904137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328090159626621729829862471038374028749134111949667045877981248207355744879943099385180535608416256552528754554997202335210908907137884936944978902760986509312 rfl
  have hInt115 : (2617029312927626830793254366688992829214545515941894047526671445554775867558301778594283424231273896065515747422100781728071590094123044715253074132612659904137 : Int) * 1099511627776 < ((2867909990575 : Int)+1) * 1003327917978806654879968105886343725116697435751274579701730136064241599167038259767179645132206414352099508143916873882798139188777582592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675237758352184925050105634847969696367563323801607533823748887856885854287095160381999109523790157799570753588919671547587230281639697655055021097239013490687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) + ((q11EdgeS004G016082F01LogK : Rat) * L2.lo))) = N3.frac (2867909990575) 1099511627776 := root129_rdn_cert (2867909990575 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2867909990577 : Int)-1) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 < (13085146564643662722104296204479727553482388781892421740714584186395579807390225410733975387868631878933653932650000489729928628950064273126513014595509948024659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2702536160948781011940771389796999599012235089897695152320936286303970694053381496934790163384940861291526605436037994201820883240669195797989173393972877328383 rfl
  have hInt119 : (13085146564643662722104296204479727553482388781892421740714584186395579807390225410733975387868631878933653932650000489729928628950064273126513014595509948024659 : Int) * 1099511627776 ≤ (2867909990577 : Int) * 5016639589894033274399840529431718625583487178756372898508650680321207995835191298835898225661032071760497540719584369413990695943887912960000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2314103428945252262459069139634719026571252088858677746187714394017237301781809801901108062276091210468970935283546375212169812703218717162010826606027122671616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) + ((q11EdgeS004G016082F01LogUp - q11EdgeS004G016082F01LogDown) / q11EdgeS004G016082F01LogDown)) + ((q11EdgeS004G016082F01LogK : Rat) * L2.hi))) = N3.frac (2867909990577) 1099511627776 := root129_rup_cert (2867909990577 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082F01LogPositive.lo = N3.frac (2867909990575) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G016082F01LogPositive.hi = N3.frac (2867909990577) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2867909990575 : Int) * 1099511627776 = (2867909990575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) + ((q11EdgeS004G016082F01LogK : Rat) * L2.lo))) = q11EdgeS004G016082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2867909990577 : Int) * 1099511627776 = (2867909990577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082F01LogY * q11EdgeS004G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082F01LogY) * q11EdgeS004G016082F01LogP6) / ((1 : Rat) - (q11EdgeS004G016082F01LogY ^ 2))))) + ((q11EdgeS004G016082F01LogUp - q11EdgeS004G016082F01LogDown) / q11EdgeS004G016082F01LogDown)) + ((q11EdgeS004G016082F01LogK : Rat) * L2.hi))) = q11EdgeS004G016082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082F01LogValue : QI := ⟨((2867909990575 : Rat) / 1099511627776), ((2867909990577 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082F01LogValue_exact : logI q11EdgeS004G016082F01LogArgument = q11EdgeS004G016082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082F01LogArgument q11EdgeS004G016082F01LogK q11EdgeS004G016082F01LogPositive q11EdgeS004G016082F01LogValue q11EdgeS004G016082F01LogK_exact q11EdgeS004G016082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F01LogArgument = N3.frac (394534804932428625250341278781481) (29059876846670990964320814062500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt7 : (0 : Int) * 29059876846670990964320814062500 < (394534804932428625250341278781481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394534804932428625250341278781480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F01LogPositive.lo = N3.frac (2867909990575) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082F01LogPositive.hi = N3.frac (2867909990577) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082F01LogValue.lo = N3.frac (2867909990575) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082F01LogValue.hi = N3.frac (2867909990577) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2867909990575 : Int) * 1099511627776 = (2867909990575 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082F01LogPositive.lo = q11EdgeS004G016082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2867909990577 : Int) * 1099511627776 = (2867909990577 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082F01LogPositive.hi = q11EdgeS004G016082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082F01AtanMagnitude : Rat := ((19467214486550816 : Rat) / 3944916357421875)
def q11EdgeS004G016082F01AtanReduced : Rat := ((3944916357421875 : Rat) / 19467214486550816)
def q11EdgeS004G016082F01AtanRatio : Rat := ((-3687549056863316 : Rat) / 81813774303625139)
def q11EdgeS004G016082F01AtanDown : Rat := ((-49557707129 : Rat) / 1099511627776)
def q11EdgeS004G016082F01AtanUp : Rat := ((-6194713391 : Rat) / 137438953472)
def q11EdgeS004G016082F01AtanIndex : Nat := 1
theorem q11EdgeS004G016082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082F01AtanArgument = q11EdgeS004G016082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082F01AtanArgument = N3.frac (19467214486550816) (3944916357421875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (0 : Int) * 3944916357421875 ≤ (19467214486550816 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19467214486550816 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082F01AtanMagnitude = N3.frac (19467214486550816) (3944916357421875) := rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19467214486550816 : Int) * 3944916357421875 = (19467214486550816 : Int) * 3944916357421875 := rfl
  have hBridge11 : q11EdgeS004G016082F01AtanArgument = q11EdgeS004G016082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082F01AtanMagnitude = q11EdgeS004G016082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G016082F01AtanMagnitude = N3.frac (19467214486550816) (3944916357421875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt5 : (1 : Int) * 3944916357421875 < (19467214486550816 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15522298129128940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3944916357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3944916357421875 * (19467214486550816 : Int) = (3944916357421875 : Int) * 1 * (19467214486550816 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082F01AtanMagnitude) = N3.frac (3944916357421875) (19467214486550816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082F01AtanReduced = N3.frac (3944916357421875) (19467214486550816) := rfl
  have hInt14 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3944916357421875 : Int) * 19467214486550816 = (3944916357421875 : Int) * 19467214486550816 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082F01AtanMagnitude) = q11EdgeS004G016082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082F01AtanIndex_exact : atIdx q11EdgeS004G016082F01AtanReduced = q11EdgeS004G016082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G016082F01AtanReduced = N3.frac (3944916357421875) (19467214486550816) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19467214486550816 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19467214486550815 rfl
  have hInt12 : (1 : Int) * 19467214486550816 ≤ (3944916357421875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12092116372824184 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19467214486550816 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19467214486550815 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3944916357421875 : Int) * 8 < (3 : Int) * 19467214486550816 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26842312600277447 rfl
  have hBridge25 : q11EdgeS004G016082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G016082F01AtanIndex]
theorem q11EdgeS004G016082F01AtanRatio_exact : (q11EdgeS004G016082F01AtanReduced - (q11EdgeS004G016082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082F01AtanReduced * ((q11EdgeS004G016082F01AtanIndex : Rat) / 4)) = q11EdgeS004G016082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G016082F01AtanReduced = N3.frac (3944916357421875) (19467214486550816) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G016082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G016082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3944916357421875 : Int) * 4 - (1 : Int) * 19467214486550816) * (19467214486550816 : Int) = (-921887264215829 : Int) * 19467214486550816 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082F01AtanReduced - ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-921887264215829) (19467214486550816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77868857946203264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3944916357421875 : Int) * (1 : Int) * (77868857946203264 : Int) = (3944916357421875 : Int) * 19467214486550816 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082F01AtanReduced * ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944916357421875) (77868857946203264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77868857946203264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77868857946203264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 77868857946203264 + (3944916357421875 : Int) * 1) * (77868857946203264 : Int) = (81813774303625139 : Int) * 1 * 77868857946203264 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082F01AtanReduced * ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (81813774303625139) (77868857946203264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19467214486550816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77868857946203264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81813774303625139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81813774303625139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-921887264215829 : Int) * 77868857946203264 * (81813774303625139 : Int) = (-3687549056863316 : Int) * 19467214486550816 * (81813774303625139 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082F01AtanReduced - ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F01AtanReduced * ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3687549056863316) (81813774303625139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082F01AtanRatio = N3.frac (-3687549056863316) (81813774303625139) := rfl
  have hInt35 : (81813774303625139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (81813774303625139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3687549056863316 : Int) * 81813774303625139 = (-3687549056863316 : Int) * 81813774303625139 := rfl
  have hBridge38 : ((q11EdgeS004G016082F01AtanReduced - ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F01AtanReduced * ((q11EdgeS004G016082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082F01AtanDown_exact : rdn q11EdgeS004G016082F01AtanRatio = q11EdgeS004G016082F01AtanDown := by
  have hBridge1 : q11EdgeS004G016082F01AtanRatio = N3.frac (-3687549056863316) (81813774303625139) := rfl
  have hInt2 : 0 < (81813774303625139 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-49557707129 : Int) * 81813774303625139 ≤ (-3687549056863316 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41522401662850715 rfl
  have hInt4 : (-3687549056863316 : Int) * 1099511627776 < ((-49557707129 : Int)+1) * 81813774303625139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40291372640774423 rfl
  have hBridge5 : (rdn q11EdgeS004G016082F01AtanRatio) = N3.frac (-49557707129) 1099511627776 := root129_rdn_cert (-49557707129 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49557707129 : Int) * 1099511627776 = (-49557707129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082F01AtanRatio) = q11EdgeS004G016082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082F01AtanUp_exact : rup q11EdgeS004G016082F01AtanRatio = q11EdgeS004G016082F01AtanUp := by
  have hBridge1 : q11EdgeS004G016082F01AtanRatio = N3.frac (-3687549056863316) (81813774303625139) := rfl
  have hInt2 : 0 < (81813774303625139 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-49557707128 : Int)-1) * 81813774303625139 < (-3687549056863316 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41522401662850714 rfl
  have hInt4 : (-3687549056863316 : Int) * 1099511627776 ≤ (-49557707128 : Int) * 81813774303625139 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40291372640774424 rfl
  have hBridge5 : (rup q11EdgeS004G016082F01AtanRatio) = N3.frac (-49557707128) 1099511627776 := root129_rup_cert (-49557707128 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F01AtanUp = N3.frac (-6194713391) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49557707128 : Int) * 137438953472 = (-6194713391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082F01AtanRatio) = q11EdgeS004G016082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082F01AtanH0 : Rat := ((1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G016082F01AtanH1 : Rat := ((352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G016082F01AtanH2 : Rat := ((174664438030638192761387096214354559151274484850393842615667740871195744899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G016082F01AtanH3 : Rat := ((144460422851412225297771780239175074065580985219295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G016082F01AtanH4 : Rat := ((13276080318737967284964167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G016082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F01AtanP1 : Rat := ((2455966335883737422641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G016082F01AtanP2 : Rat := ((6031770642994190943752917413646157459414881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G016082F01AtanP3 : Rat := ((14813825644965538000420377373717458957492259409567698494861720721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G016082F01AtanP4 : Rat := ((36382257089686555659130656747603242076130844765023152514129694854803199586666884244161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G016082F01AtanP5 : Rat := ((89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G016082F01AtanP6 : Rat := ((219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G016082F01AtanH6_exact : hsum (-q11EdgeS004G016082F01AtanDown ^ 2) 6 0 = q11EdgeS004G016082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge8 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (-2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082F01AtanH5_exact : hsum (-q11EdgeS004G016082F01AtanDown ^ 2) 5 1 = q11EdgeS004G016082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge8 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (-2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2455966335883737422641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH6)) = q11EdgeS004G016082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F01AtanDown ^ 2) 5 0 q11EdgeS004G016082F01AtanH6 q11EdgeS004G016082F01AtanH5 q11EdgeS004G016082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8636da271eeeafd : q11EdgeS004G016082F01AtanH4 = N3.frac (13276080318737967284964167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanH4_exact : hsum (-q11EdgeS004G016082F01AtanDown ^ 2) 4 2 = q11EdgeS004G016082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge8 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (-2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F01AtanH4 = N3.frac (13276080318737967284964167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8636da271eeeafd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2455966335883737422641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2455966335883737422641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH5) = N3.frac (-2455966335883737422641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2455966335883737422641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276080318737967284964167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH5)) = N3.frac (13276080318737967284964167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276080318737967284964167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276080318737967284964167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH5)) = q11EdgeS004G016082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F01AtanDown ^ 2) 4 1 q11EdgeS004G016082F01AtanH5 q11EdgeS004G016082F01AtanH4 q11EdgeS004G016082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f383148f7f6cae1 : q11EdgeS004G016082F01AtanH3 = N3.frac (144460422851412225297771780239175074065580985219295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanH3_exact : hsum (-q11EdgeS004G016082F01AtanDown ^ 2) 3 3 = q11EdgeS004G016082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge8 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (-2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F01AtanH3 = N3.frac (144460422851412225297771780239175074065580985219295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f383148f7f6cae1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F01AtanH4 = N3.frac (13276080318737967284964167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8636da271eeeafd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2455966335883737422641 : Int) * (13276080318737967284964167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32605606335309086341859742819563554336619505047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH4) = N3.frac (-32605606335309086341859742819563554336619505047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32605606335309086341859742819563554336619505047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144460422851412225297771780239175074065580985219295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH4)) = N3.frac (144460422851412225297771780239175074065580985219295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144460422851412225297771780239175074065580985219295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144460422851412225297771780239175074065580985219295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH4)) = q11EdgeS004G016082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F01AtanDown ^ 2) 3 2 q11EdgeS004G016082F01AtanH4 q11EdgeS004G016082F01AtanH3 q11EdgeS004G016082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_952955a66888a9b2 : q11EdgeS004G016082F01AtanH2 = N3.frac (174664438030638192761387096214354559151274484850393842615667740871195744899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanH2_exact : hsum (-q11EdgeS004G016082F01AtanDown ^ 2) 2 4 = q11EdgeS004G016082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge8 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (-2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F01AtanH2 = N3.frac (174664438030638192761387096214354559151274484850393842615667740871195744899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_952955a66888a9b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F01AtanH3 = N3.frac (144460422851412225297771780239175074065580985219295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f383148f7f6cae1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2455966335883737422641 : Int) * (144460422851412225297771780239175074065580985219295 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-50684276484371173471871271838874783129284188058486847674254611354722585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH3) = N3.frac (-50684276484371173471871271838874783129284188058486847674254611354722585) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-50684276484371173471871271838874783129284188058486847674254611354722585 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174664438030638192761387096214354559151274484850393842615667740871195744899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH3)) = N3.frac (174664438030638192761387096214354559151274484850393842615667740871195744899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174664438030638192761387096214354559151274484850393842615667740871195744899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174664438030638192761387096214354559151274484850393842615667740871195744899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH3)) = q11EdgeS004G016082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F01AtanDown ^ 2) 2 3 q11EdgeS004G016082F01AtanH3 q11EdgeS004G016082F01AtanH2 q11EdgeS004G016082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe9560c67a67b95c : q11EdgeS004G016082F01AtanH1 = N3.frac (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanH1_exact : hsum (-q11EdgeS004G016082F01AtanDown ^ 2) 1 5 = q11EdgeS004G016082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge8 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (-2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F01AtanH1 = N3.frac (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe9560c67a67b95c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F01AtanH2 = N3.frac (174664438030638192761387096214354559151274484850393842615667740871195744899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_952955a66888a9b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2455966335883737422641 : Int) * (174664438030638192761387096214354559151274484850393842615667740871195744899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-428969979879298600279442254469187116141885093308729882627400370072106719909909558717848382858259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH2) = N3.frac (-428969979879298600279442254469187116141885093308729882627400370072106719909909558717848382858259) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-428969979879298600279442254469187116141885093308729882627400370072106719909909558717848382858259 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH2)) = N3.frac (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH2)) = q11EdgeS004G016082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F01AtanDown ^ 2) 1 4 q11EdgeS004G016082F01AtanH2 q11EdgeS004G016082F01AtanH1 q11EdgeS004G016082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61a7daf6c0d74df6 : q11EdgeS004G016082F01AtanH0 = N3.frac (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanH0_exact : hsum (-q11EdgeS004G016082F01AtanDown ^ 2) 0 6 = q11EdgeS004G016082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge8 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (-2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F01AtanH0 = N3.frac (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61a7daf6c0d74df6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F01AtanH1 = N3.frac (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe9560c67a67b95c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2455966335883737422641 : Int) * (352008890947070864994899139263506911793304361095538977158634464920594148033895781195070895961676781 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-864521986097775741319083476530624302348650914434631569977377007252646667197214476619482463599900852737610528549633398621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH1) = N3.frac (-864521986097775741319083476530624302348650914434631569977377007252646667197214476619482463599900852737610528549633398621) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-864521986097775741319083476530624302348650914434631569977377007252646667197214476619482463599900852737610528549633398621 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH1)) = N3.frac (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F01AtanDown ^ 2)) * q11EdgeS004G016082F01AtanH1)) = q11EdgeS004G016082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F01AtanDown ^ 2) 0 5 q11EdgeS004G016082F01AtanH1 q11EdgeS004G016082F01AtanH0 q11EdgeS004G016082F01AtanH1_exact hBridge33
theorem q11EdgeS004G016082F01AtanP0_exact : (q11EdgeS004G016082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2bd3e986165fe68e : q11EdgeS004G016082F01AtanP1 = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanP1_exact : (q11EdgeS004G016082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G016082F01AtanP1 = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bd3e986165fe68e
  have hBridge2 : q11EdgeS004G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge10 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2455966335883737422641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01AtanP0 * (q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2455966335883737422641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2455966335883737422641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F01AtanP0 * (q11EdgeS004G016082F01AtanDown ^ 2)) = q11EdgeS004G016082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01AtanDown ^ 2) 0 q11EdgeS004G016082F01AtanP0 q11EdgeS004G016082F01AtanP1 q11EdgeS004G016082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a8108a752594f6e : q11EdgeS004G016082F01AtanP2 = N3.frac (6031770642994190943752917413646157459414881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanP2_exact : (q11EdgeS004G016082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G016082F01AtanP2 = N3.frac (6031770642994190943752917413646157459414881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a8108a752594f6e
  have hBridge2 : q11EdgeS004G016082F01AtanP1 = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bd3e986165fe68e
  have hBridge3 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge10 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2455966335883737422641 : Int) * (2455966335883737422641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6031770642994190943752917413646157459414881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01AtanP1 * (q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (6031770642994190943752917413646157459414881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6031770642994190943752917413646157459414881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6031770642994190943752917413646157459414881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F01AtanP1 * (q11EdgeS004G016082F01AtanDown ^ 2)) = q11EdgeS004G016082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01AtanDown ^ 2) 1 q11EdgeS004G016082F01AtanP1 q11EdgeS004G016082F01AtanP2 q11EdgeS004G016082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_20ac4a95f030c200 : q11EdgeS004G016082F01AtanP3 = N3.frac (14813825644965538000420377373717458957492259409567698494861720721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanP3_exact : (q11EdgeS004G016082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G016082F01AtanP3 = N3.frac (14813825644965538000420377373717458957492259409567698494861720721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20ac4a95f030c200
  have hBridge2 : q11EdgeS004G016082F01AtanP2 = N3.frac (6031770642994190943752917413646157459414881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a8108a752594f6e
  have hBridge3 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge10 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6031770642994190943752917413646157459414881 : Int) * (2455966335883737422641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14813825644965538000420377373717458957492259409567698494861720721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01AtanP2 * (q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (14813825644965538000420377373717458957492259409567698494861720721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14813825644965538000420377373717458957492259409567698494861720721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14813825644965538000420377373717458957492259409567698494861720721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F01AtanP2 * (q11EdgeS004G016082F01AtanDown ^ 2)) = q11EdgeS004G016082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01AtanDown ^ 2) 2 q11EdgeS004G016082F01AtanP2 q11EdgeS004G016082F01AtanP3 q11EdgeS004G016082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2d96f28b60dd60e9 : q11EdgeS004G016082F01AtanP4 = N3.frac (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanP4_exact : (q11EdgeS004G016082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G016082F01AtanP4 = N3.frac (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d96f28b60dd60e9
  have hBridge2 : q11EdgeS004G016082F01AtanP3 = N3.frac (14813825644965538000420377373717458957492259409567698494861720721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20ac4a95f030c200
  have hBridge3 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge10 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14813825644965538000420377373717458957492259409567698494861720721 : Int) * (2455966335883737422641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01AtanP3 * (q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F01AtanP3 * (q11EdgeS004G016082F01AtanDown ^ 2)) = q11EdgeS004G016082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01AtanDown ^ 2) 3 q11EdgeS004G016082F01AtanP3 q11EdgeS004G016082F01AtanP4 q11EdgeS004G016082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6f52caea34760d5c : q11EdgeS004G016082F01AtanP5 = N3.frac (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanP5_exact : (q11EdgeS004G016082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G016082F01AtanP5 = N3.frac (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f52caea34760d5c
  have hBridge2 : q11EdgeS004G016082F01AtanP4 = N3.frac (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d96f28b60dd60e9
  have hBridge3 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge10 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36382257089686555659130656747603242076130844765023152514129694854803199586666884244161 : Int) * (2455966335883737422641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01AtanP4 * (q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F01AtanP4 * (q11EdgeS004G016082F01AtanDown ^ 2)) = q11EdgeS004G016082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01AtanDown ^ 2) 4 q11EdgeS004G016082F01AtanP4 q11EdgeS004G016082F01AtanP5 q11EdgeS004G016082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_979c6257118f31d6 : q11EdgeS004G016082F01AtanP6 = N3.frac (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanP6_exact : (q11EdgeS004G016082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G016082F01AtanP6 = N3.frac (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_979c6257118f31d6
  have hBridge2 : q11EdgeS004G016082F01AtanP5 = N3.frac (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f52caea34760d5c
  have hBridge3 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49557707129 : Int) * (-49557707129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455966335883737422641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F01AtanDown ^ 2) = (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanDown) := pow_two q11EdgeS004G016082F01AtanDown
  have hBridge10 : (q11EdgeS004G016082F01AtanDown ^ 2) = N3.frac (2455966335883737422641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89353598635737618511230474619302874008629406604423326728396770454749007101327360885002645109695733493449201 : Int) * (2455966335883737422641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F01AtanP5 * (q11EdgeS004G016082F01AtanDown ^ 2)) = N3.frac (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F01AtanP5 * (q11EdgeS004G016082F01AtanDown ^ 2)) = q11EdgeS004G016082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F01AtanDown ^ 2) 5 q11EdgeS004G016082F01AtanP5 q11EdgeS004G016082F01AtanP6 q11EdgeS004G016082F01AtanP5_exact hBridge19
def q11EdgeS004G016082F01AtanSeries : QI := ⟨((-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903 : Rat) / (6435 * 2 ^ 520)), ((-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G016082F01AtanShifted : QI := ⟨((421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057 : Rat) / (613689422607421875 * 2 ^ 520)), ((421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G016082F01AtanPositive : QI := ⟨((2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161 : Rat) / (613689422607421875 * 2 ^ 520)), ((2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G016082F01AtanValue : QI := ⟨((753638063101 : Rat) / 549755813888), ((376819031551 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c599845cba2198a6 : q11EdgeS004G016082F01AtanSeries.lo = N3.frac (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d44a8e76a60bb710 : q11EdgeS004G016082F01AtanSeries.hi = N3.frac (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanSeries_exact : atser q11EdgeS004G016082F01AtanRatio = q11EdgeS004G016082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082F01AtanRatio q11EdgeS004G016082F01AtanDown q11EdgeS004G016082F01AtanUp q11EdgeS004G016082F01AtanH0 q11EdgeS004G016082F01AtanP6 q11EdgeS004G016082F01AtanSeries
    q11EdgeS004G016082F01AtanDown_exact q11EdgeS004G016082F01AtanUp_exact q11EdgeS004G016082F01AtanH0_exact q11EdgeS004G016082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F01AtanDown = N3.frac (-49557707129) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082F01AtanUp = N3.frac (-6194713391) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G016082F01AtanH0 = N3.frac (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61a7daf6c0d74df6
  have hBridge7 : q11EdgeS004G016082F01AtanP6 = N3.frac (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_979c6257118f31d6
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-49557707129 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49557707128 rfl
  have hBridge11 : q11EdgeS004G016082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-49557707129 : Int) * (1277349167666921976138360906664960253490855716536031007281199004480367926231139176865054967410068325708034459597960375822499 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-63302495952709235514358816194605004368925427479688067034904526812004432518327872087116526429394805731318153310995503390758177930895371 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanH0) = N3.frac (-63302495952709235514358816194605004368925427479688067034904526812004432518327872087116526429394805731318153310995503390758177930895371) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082F01AtanDown) = N3.frac (49557707129) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-49557707129) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (49557707129 : Int) * (219449430239438637918700001868121910887538209656040452319162450952638610863243917202243151013891817932753290925863150949000759841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10875410593432016363341608804992138541032455049931052561809741578884691326938039919599491139792570123600777808314859286263698071398742606489 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082F01AtanDown) * q11EdgeS004G016082F01AtanP6) = N3.frac (10875410593432016363341608804992138541032455049931052561809741578884691326938039919599491139792570123600777808314859286263698071398742606489) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10875410593432016363341608804992138541032455049931052561809741578884691326938039919599491139792570123600777808314859286263698071398742606489 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10875410593432016363341608804992138541032455049931052561809741578884691326938039919599491139792570123600777808314859286263698071398742606489 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082F01AtanDown) * q11EdgeS004G016082F01AtanP6) / (13 : Rat)) = N3.frac (10875410593432016363341608804992138541032455049931052561809741578884691326938039919599491139792570123600777808314859286263698071398742606489) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-63302495952709235514358816194605004368925427479688067034904526812004432518327872087116526429394805731318153310995503390758177930895371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10875410593432016363341608804992138541032455049931052561809741578884691326938039919599491139792570123600777808314859286263698071398742606489 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanH0) - (((-q11EdgeS004G016082F01AtanDown) * q11EdgeS004G016082F01AtanP6) / (13 : Rat))) = N3.frac (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-63302495952709235514358816194605004368925427479688067034904526812004432518327872087116526429394805731318153310995503390758177930895371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10875410593432016363341608804992138541032455049931052561809741578884691326938039919599491139792570123600777808314859286263698071398742606489 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-994864283442649857161764702201693916559171129079927786370702081141068496711155135004801758234738906348803973682847231990684054394043970155242365874482215434793 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanH0) + (((-q11EdgeS004G016082F01AtanDown) * q11EdgeS004G016082F01AtanP6) / (13 : Rat))) = N3.frac (-994864283442649857161764702201693916559171129079927786370702081141068496711155135004801758234738906348803973682847231990684054394043970155242365874482215434793) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6194713391 : Int) * 1099511627776 - (-49557707129 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G016082F01AtanUp - q11EdgeS004G016082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-994864283442649857161764702201693916559171129079927786370702081141068496711155135004801758234738906348803973682847231990684054394043970155242365874482215434793 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanH0) + (((-q11EdgeS004G016082F01AtanDown) * q11EdgeS004G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F01AtanUp - q11EdgeS004G016082F01AtanDown)) = N3.frac (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082F01AtanSeries.lo = N3.frac (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c599845cba2198a6
  have hBridge53 : q11EdgeS004G016082F01AtanSeries.hi = N3.frac (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d44a8e76a60bb710
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanH0) - (((-q11EdgeS004G016082F01AtanDown) * q11EdgeS004G016082F01AtanP6) / (13 : Rat))) = q11EdgeS004G016082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082F01AtanDown * q11EdgeS004G016082F01AtanH0) + (((-q11EdgeS004G016082F01AtanDown) * q11EdgeS004G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F01AtanUp - q11EdgeS004G016082F01AtanDown)) = q11EdgeS004G016082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9fe772bf712efe93 : q11EdgeS004G016082F01AtanShifted.lo = N3.frac (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4375e6ba3ae68863 : q11EdgeS004G016082F01AtanShifted.hi = N3.frac (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanShifted_exact : atanS q11EdgeS004G016082F01AtanReduced = q11EdgeS004G016082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082F01AtanReduced q11EdgeS004G016082F01AtanRatio q11EdgeS004G016082F01AtanIndex q11EdgeS004G016082F01AtanSeries q11EdgeS004G016082F01AtanShifted
    q11EdgeS004G016082F01AtanIndex_exact q11EdgeS004G016082F01AtanRatio_exact q11EdgeS004G016082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082F01AtanSeries.lo = N3.frac (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c599845cba2198a6
  have hBridge9 : q11EdgeS004G016082F01AtanSeries.hi = N3.frac (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d44a8e76a60bb710
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-994864283442649867928421189699390116267363846022144941992832580572810532902799298100646171903398426752300202077491654355454084625754663556303456559237395858903 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G016082F01AtanSeries.lo) = N3.frac (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-994864283422561405240481292192753338385452103902435557322652991785289821675965867865496566469264736575590402848433745688917802775711762431746145758536238152233 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G016082F01AtanSeries.hi) = N3.frac (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082F01AtanShifted.lo = N3.frac (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fe772bf712efe93
  have hBridge21 : q11EdgeS004G016082F01AtanShifted.hi = N3.frac (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4375e6ba3ae68863
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G016082F01AtanSeries.lo) = q11EdgeS004G016082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G016082F01AtanSeries.hi) = q11EdgeS004G016082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_35bea8358013b619 : q11EdgeS004G016082F01AtanPositive.lo = N3.frac (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14a7397f382e6754 : q11EdgeS004G016082F01AtanPositive.hi = N3.frac (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F01AtanPositive_exact : atanP q11EdgeS004G016082F01AtanMagnitude = q11EdgeS004G016082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082F01AtanMagnitude q11EdgeS004G016082F01AtanReduced q11EdgeS004G016082F01AtanShifted q11EdgeS004G016082F01AtanPositive
    q11EdgeS004G016082F01AtanReduced_exact q11EdgeS004G016082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F01AtanMagnitude = N3.frac (19467214486550816) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (1 : Int) * 3944916357421875 < (19467214486550816 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15522298129128940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082F01AtanShifted.lo = N3.frac (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fe772bf712efe93
  have hBridge24 : q11EdgeS004G016082F01AtanShifted.hi = N3.frac (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4375e6ba3ae68863
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (421151983660785210518774865370434636434708717161220298646608436220121560615897094726273378735831107528093284171551810912347400158462263796236725299497216859743746877513799719 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F01AtanShifted.hi) = N3.frac (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (421151983658869425422404657540999550051097011976112290259680983661228082075830680599399544524548605652013870708272623831218785388159769704628087414071712717973964441900804057 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F01AtanShifted.lo) = N3.frac (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082F01AtanPositive.lo = N3.frac (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35bea8358013b619
  have hBridge46 : q11EdgeS004G016082F01AtanPositive.hi = N3.frac (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14a7397f382e6754
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F01AtanShifted.hi) = q11EdgeS004G016082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F01AtanShifted.lo) = q11EdgeS004G016082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082F01AtanValue_exact : atanI q11EdgeS004G016082F01AtanArgument = q11EdgeS004G016082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082F01AtanArgument q11EdgeS004G016082F01AtanMagnitude q11EdgeS004G016082F01AtanPositive q11EdgeS004G016082F01AtanValue
    q11EdgeS004G016082F01AtanMagnitude_exact q11EdgeS004G016082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F01AtanArgument = N3.frac (19467214486550816) (3944916357421875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3944916357421875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944916357421874 rfl
  have hInt7 : (0 : Int) * 3944916357421875 ≤ (19467214486550816 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19467214486550816 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F01AtanPositive.lo = N3.frac (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35bea8358013b619
  have hBridge10 : q11EdgeS004G016082F01AtanPositive.hi = N3.frac (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14a7397f382e6754
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1507276126202 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2026104444481698392268733093567238550601372300520378061585972262678406391306217545229531707531013188254758896593118806483889607333005981944476779938725129610422456737842855936 rfl
  have hInt13 : (2887615584690714350905934938610336571698067399114769209623074753304538032839060284217813185221295656970003405256712916860542487764356606976206670697447775160754098798507059161 : Int) * 1099511627776 < ((1507276126202 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80322411699468901084754476341321503850036856108334130446525732691455706680190530837852596880706136871836684642966099210541697254271268485340127565038326389577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G016082F01AtanPositive.lo) = N3.frac (1507276126202) 1099511627776 := root129_rdn_cert (1507276126202 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1507276126204 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2026105589659743445723024609185083752938806144506329654312592775889236169009050641640137923674354323213006971974683722067472709370102712087840845137192950916188161206206332927 rfl
  have hInt17 : (2887615584692630136012837280720677494548446542149420018282259251646575072339289188321536329922510199226419740242050700567304080440839525596287465105809665554672965771638872103 : Int) * 1099511627776 ≤ (1507276126204 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80321266521423847630462960723476301512603012122382537719905219480625928977357434427246380737365001913588609261401183626958595217174538341976062366570505083811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G016082F01AtanPositive.hi) = N3.frac (1507276126204) 1099511627776 := root129_rup_cert (1507276126204 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082F01AtanValue.lo = N3.frac (753638063101) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G016082F01AtanValue.hi = N3.frac (376819031551) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1507276126202 : Int) * 549755813888 = (753638063101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082F01AtanPositive.lo) = q11EdgeS004G016082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1507276126204 : Int) * 274877906944 = (376819031551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082F01AtanPositive.hi) = q11EdgeS004G016082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082F01 : EV := ⟨⟨((1155388877335 : Rat) / 549755813888), ((577694438669 : Rat) / 274877906944)⟩, ⟨((2867909990575 : Rat) / 2199023255552), ((2867909990577 : Rat) / 2199023255552)⟩, ⟨((753638063101 : Rat) / 549755813888), ((376819031551 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G016082F01AtU_exact : edge q11EdgeS004G016082F01U q11EdgeS004G016082Y = q11EdgeS004G016082F01 := by
  refine q11Edge082_exact q11EdgeS004G016082F01U q11EdgeS004G016082Y q11EdgeS004G016082F01LogArgument q11EdgeS004G016082F01AtanArgument q11EdgeS004G016082F01LogValue q11EdgeS004G016082F01AtanValue q11EdgeS004G016082F01
    q11EdgeS004G016082F01LogArgument_exact q11EdgeS004G016082F01AtanArgument_exact q11EdgeS004G016082F01LogValue_exact q11EdgeS004G016082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F01U = N3.frac (9733607243275408) (2695360683038125) := rfl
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
  have hInt18 : (0 : Int) * 2695360683038125 ≤ (9733607243275408 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9733607243275408 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082F01LogValue.lo = N3.frac (2867909990575) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082F01LogValue.hi = N3.frac (2867909990577) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2867909990575 : Int) * (2199023255552 : Int) = (2867909990575 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.lo) = N3.frac (2867909990575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2867909990577 : Int) * (2199023255552 : Int) = (2867909990577 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.hi) = N3.frac (2867909990577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082F01AtanValue.lo = N3.frac (753638063101) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G016082F01AtanValue.hi = N3.frac (376819031551) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2867909990575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (668886735023 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.lo) - (1 : Rat)) = N3.frac (668886735023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (370447551506335001477120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9733607243275408 : Int) * (668886735023 : Int) * (370447551506335001477120000 : Int) = (406917548059419458094263399 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.lo) - (1 : Rat))) = N3.frac (406917548059419458094263399) (370447551506335001477120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (753638063101 : Int) * (4741728659281088018907136 : Int) = (4756862596324598561484375 : Int) * 8625154185722 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.lo) = N3.frac (4756862596324598561484375) (4741728659281088018907136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370447551506335001477120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((406917548059419458094263399 : Int) * 4741728659281088018907136 + (4756862596324598561484375 : Int) * 370447551506335001477120000) * (2963580412050680011816960000 : Int) = (6228379507178229765681841567 : Int) * 370447551506335001477120000 * 4741728659281088018907136 := rfl
  have hBridge57 : ((q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.lo)) = N3.frac (6228379507178229765681841567) (2963580412050680011816960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2867909990577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (668886735025 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.hi) - (1 : Rat)) = N3.frac (668886735025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14817902060253400059084800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9733607243275408 : Int) * (668886735025 : Int) * (14817902060253400059084800 : Int) = (16276701922425446359986913 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.hi) - (1 : Rat))) = N3.frac (16276701922425446359986913) (14817902060253400059084800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2370864329640544009453568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (376819031551 : Int) * (2370864329640544009453568 : Int) = (2378431298165455213828125 : Int) * 8625154185722 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.hi) = N3.frac (2378431298165455213828125) (2370864329640544009453568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14817902060253400059084800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2370864329640544009453568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (59271608241013600236339200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((16276701922425446359986913 : Int) * 2370864329640544009453568 + (2378431298165455213828125 : Int) * 14817902060253400059084800) * (59271608241013600236339200 : Int) = (124567590143838165785650777 : Int) * 14817902060253400059084800 * 2370864329640544009453568 := rfl
  have hBridge77 : ((q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.hi)) = N3.frac (124567590143838165785650777) (59271608241013600236339200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2963580412050680011816960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2310777754670 : Int) * 2963580412050680011816960000 ≤ (6228379507178229765681841567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1752318261932788032305364992 rfl
  have hInt80 : (6228379507178229765681841567 : Int) * 1099511627776 < ((2310777754670 : Int)+1) * 2963580412050680011816960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211262150117891979511595007 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.lo))) = N3.frac (2310777754670) 1099511627776 := root129_rdn_cert (2310777754670 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (59271608241013600236339200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2310777754676 : Int)-1) * 59271608241013600236339200 < (124567590143838165785650777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39482239029089805063421951 rfl
  have hInt84 : (124567590143838165785650777 : Int) * 1099511627776 ≤ (2310777754676 : Int) * 59271608241013600236339200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19789369211923795172917248 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.hi))) = N3.frac (2310777754676) 1099511627776 := root129_rup_cert (2310777754676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082F01.g.lo = N3.frac (1155388877335) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2310777754670 : Int) * 549755813888 = (1155388877335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.lo))) = q11EdgeS004G016082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082F01.g.hi = N3.frac (577694438669) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2310777754676 : Int) * 274877906944 = (577694438669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F01AtanValue.hi))) = q11EdgeS004G016082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082F01.l.lo = N3.frac (2867909990575) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2867909990575 : Int) * 2199023255552 = (2867909990575 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.lo) = q11EdgeS004G016082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082F01.l.hi = N3.frac (2867909990577) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2867909990577 : Int) * 2199023255552 = (2867909990577 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F01LogValue.hi) = q11EdgeS004G016082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082F01.a.lo = N3.frac (753638063101) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (753638063101 : Int) * 549755813888 = (753638063101 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G016082F01AtanValue.lo = q11EdgeS004G016082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082F01.a.hi = N3.frac (376819031551) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (376819031551 : Int) * 274877906944 = (376819031551 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G016082F01AtanValue.hi = q11EdgeS004G016082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082F01_exact : edge (q11EdgeS004G016082X + frequencyEdge 1) q11EdgeS004G016082Y = q11EdgeS004G016082F01 := by
  rw [q11EdgeS004G016082F01U_exact]
  exact q11EdgeS004G016082F01AtU_exact

end Li2Lean.P0.Q11Data
end
